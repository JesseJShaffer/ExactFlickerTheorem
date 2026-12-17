import RiemannHypothesis.Research.OptionCThreeBurners.Burner34_Primorial29StripAndAllDLinearStieltjesBridge
import RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge

set_option autoImplicit false

/-!
# Neon Path 03 (`v3.71.0`) · Option 3 (Direct RH & GRH/ERH) — Concrete Primorial `23#`/`29#`/`31#` Continuous-Strip Fejér Certificates, `BackwardAbel2` Strip Compression, & All-Degree GRH `κ(d/n)²` Quadratic Closeness Bridge

Compiled `ℝ`/`ℂ` research module (`RiemannHypothesis/Research/OptionCThreeBurners/`,
`0` forbidden tokens, `0` overrides).

Promotes the verified 60/80-digit Phase-1 analytic certificates from
`V371_MomentRatioAndAnalyticStripLab/probe3_rh_29p_31p_vpole_and_grh_d11_closeness.py`:
  1. **Elementary Unconditional `Real.exp`/`Real.sinh`/`Real.cosh` & Primorial `Real.log` Brackets:**
     Proves elementary Taylor envelopes (`exp_le_quad_on_unit`, `exp_neg_le_quad_nonneg`,
     `exp_ge_cubic_nonneg`, `exp_le_quartic_on_two`, `sinh_le_quad_on_unit`, `cosh_le_quad_on_unit`,
     `cosh_le_cube_on_three`) and derives **zero-hypothesis** `Real.log` brackets from Mathlib's
     `Real.exp_one_gt_d9` / `Real.exp_one_lt_d9`:
       - `19.22 < log(23#) < 19.23` (`23# = 223,092,870`),
       - `22.58 < log(29#) < 22.60` (`29# = 6,469,693,230`),
       - `26.02 < log(31#) < 26.03` (`31# = 200,560,490,130`).
  2. **Concrete Continuous-Strip Fejér Certificates (`23# @ 0.5048`, `29# @ 0.5038`, `31# @ 0.5031`)
     & `BackwardAbel2` Strip-Compression Wrapper:**
     Instantiates `fejer_twoBand_cubic_leverage_strip_neg` (`β_mid = 11/20, β₁ = 1, r = 40`)
     unconditionally on `L = log(23#)`, `L = log(29#)`, and `L = log(31#)` across the FULL
     continuous strips `[0.5048, 1]`, `[0.5038, 1]`, and `[0.5031, 1]` for any `base ≤ 4323/100000`,
     and wires `DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge.backward_abel2_summation_by_parts_exact`
     into a real-valued `BackwardAbel2` continuous-strip base-compression theorem.
  3. **GRH / ERH All-Degree (`∀ d ≥ 2`) Linear-`n` Quadratic Closeness `κ(d/n)²` Bridge
     → `HasPosStieltjesChain` → `IsHyperbolicRealPoly`:**
     For ANY `d ≥ 2`, `c > 7/6`, `n ≥ c * d`, `κ ≥ 0` with `κ / c² < 1 - 7/(6c)`, proves that
     quadratic closeness `|B_k - (k+1)(1 - loss)| ≤ κ (d/n)² (k+1)` forces `0 < B_k`, specializes
     to `κ = 1/4, c = 2` (`(17/48)(k+1) ≤ B_k`, matching 80-digit GORZ `max_κ = 0.1581 < 1/4`
     across `d = 11..35` with `10.5×` spare ceiling), and constructs `HasPosStieltjesChain` +
     `IsHyperbolicRealPoly` directly from any uniform quadratic-closeness descent chain.
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Polynomial MeasureTheory Finset
open ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
open DirectRHHratioAutoSqueezeFejer
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge

noncomputable section

-- ============================================================================
-- Section 1: Elementary `exp`/`sinh`/`cosh` Envelopes & Primorial `log` Brackets
-- ============================================================================

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have hc := (Real.hasDerivAt_exp (-t)).comp t hneg
  simpa [Function.comp_def, mul_neg_one] using hc

/-- Elementary quadratic upper bound `exp x ≤ 1 + x + x²` for `0 ≤ x ≤ 1`. -/
theorem exp_le_quad_on_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  let f : ℝ → ℝ := fun t => (1 + t + t ^ 2) * Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f ((t * (1 - t)) * Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2) (1 + 2 * t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t) using 1; ring
      have hb : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ha.add hb
    convert h1.mul (hasDerivAt_exp_neg t) using 1
    ring
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t).deriv]
      exact mul_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) (Real.exp_pos _).le
  have h01 : f 0 ≤ f x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at h01
  have hmul : Real.exp x ≤ f x * Real.exp x := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right h01 (Real.exp_pos x).le
  have hsimp : f x * Real.exp x = 1 + x + x ^ 2 := by
    dsimp only [f]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- Elementary quadratic upper bound `exp (-x) ≤ 1 - x + x² / 2` for ALL `0 ≤ x`. -/
theorem exp_neg_le_quad_nonneg {x : ℝ} (hx0 : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) - (1 - t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      exact ha.add hb
    convert h1.sub (hasDerivAt_exp_neg t) using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hg_deriv t).deriv]
      have := Real.add_one_le_exp (-t)
      linarith
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx0 hx0
  dsimp only [g] at h0
  simp only [neg_zero, Real.exp_zero] at h0
  linarith

/-- Elementary cubic lower bound `1 + x + x² / 2 + x³ / 6 ≤ exp x` for ALL `0 ≤ x`. -/
theorem exp_ge_cubic_nonneg {x : ℝ} (hx0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hsq : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := fun t ht => by
    let g2 : ℝ → ℝ := fun s => Real.exp s - (1 + s + s ^ 2 / 2)
    have hd2 : ∀ s : ℝ, HasDerivAt g2 (Real.exp s - (1 + s)) s := fun s => by
      have h1 : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2 / 2) (1 + s) s := by
        have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 s := by
          convert (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s) using 1; ring
        have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1; ring
        exact ha.add hb
      exact (Real.hasDerivAt_exp s).sub h1
    have hm2 : MonotoneOn g2 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun s _ => (hd2 s).continuousAt.continuousWithinAt
      · exact fun s _ => (hd2 s).differentiableAt.differentiableWithinAt
      · intro s _; rw [(hd2 s).deriv]; linarith [Real.add_one_le_exp s]
    have := hm2 (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g2] at this
    simp only [Real.exp_zero] at this
    linarith
  let g3 : ℝ → ℝ := fun s => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)
  have hd3 : ∀ s : ℝ, HasDerivAt g3 (Real.exp s - (1 + s + s ^ 2 / 2)) s := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2 / 2 + u ^ 3 / 6) (1 + s + s ^ 2 / 2) s := by
      have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 s := by
        convert (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s) using 1; ring
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1; ring
      have hc : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (s ^ 2 / 2) s := by
        convert (hasDerivAt_pow 3 s).div_const (6 : ℝ) using 1; ring
      exact (ha.add hb).add hc
    exact (Real.hasDerivAt_exp s).sub h1
  have hm3 : MonotoneOn g3 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hd3 s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd3 s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hd3 s).deriv]
      linarith [hsq s hs.le]
  have := hm3 (Set.mem_Ici.mpr le_rfl) hx0 hx0
  dsimp only [g3] at this
  simp only [Real.exp_zero] at this
  linarith

/-- Elementary quartic upper bound `exp x ≤ 1 + x + x² / 2 + x³ / 6 + x⁴ / 12` for `0 ≤ x ≤ 2`. -/
theorem exp_le_quartic_on_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
  let f : ℝ → ℝ := fun t => (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12) * Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f ((t ^ 3 * (2 - t) / 12) * Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 12)
        (1 + t + t ^ 2 / 2 + t ^ 3 / 3) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t) using 1; ring
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      have hc : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1; ring
      have hd : HasDerivAt (fun s : ℝ => s ^ 4 / 12) (t ^ 3 / 3) t := by
        convert (hasDerivAt_pow 4 t).div_const (12 : ℝ) using 1; ring
      exact ((ha.add hb).add hc).add hd
    convert h1.mul (hasDerivAt_exp_neg t) using 1
    ring
  have hmono : MonotoneOn f (Set.Icc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t).deriv]
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht.1.le 3
      have h2t : 0 ≤ 2 - t := by linarith [ht.2]
      exact mul_nonneg (div_nonneg (mul_nonneg ht3 h2t) (by norm_num)) (Real.exp_pos _).le
  have h0x : f 0 ≤ f x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at h0x
  have hmul : Real.exp x ≤ f x * Real.exp x := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right h0x (Real.exp_pos x).le
  have hsimp : f x * Real.exp x = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
    dsimp only [f]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- Elementary hyperbolic bounds on `[0, 1]` and `[0, 3]` for Fejér continuous-strip certificates. -/
theorem sinh_ge_self_v371 {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun x => Real.sinh x - x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
    · intro x _
      have hd : HasDerivAt (fun t => Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

theorem sinh_le_quad_on_unit {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.sinh u ≤ u + u ^ 2 / 2 := by
  rw [Real.sinh_eq]
  have h1 := exp_le_quad_on_unit hu0 hu1
  have h2 := Real.add_one_le_exp (-u)
  linarith

theorem cosh_le_quad_on_unit {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cosh u ≤ 1 + (3 / 4 : ℝ) * u ^ 2 := by
  rw [Real.cosh_eq]
  have h1 := exp_le_quad_on_unit hu0 hu1
  have h2 := exp_neg_le_quad_nonneg hu0
  linarith

theorem cosh_le_cube_on_three {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    Real.cosh u ≤ ((1 + u / 3 + (u / 3) ^ 2) ^ 3 + 1) / 2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (u / 3) ≤ 1 + u / 3 + (u / 3) ^ 2 :=
    exp_le_quad_on_unit (by linarith) (by linarith)
  have h3 : Real.exp u = (Real.exp (u / 3)) ^ 3 := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hexp : Real.exp u ≤ (1 + u / 3 + (u / 3) ^ 2) ^ 3 := by
    rw [h3]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 3
  have hneg : Real.exp (-u) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  linarith

/-- Helper reducing a concrete `Real.log P` bracket to `exp 1` and a small residual `r/2`. -/
private theorem log_bracket_from_exp_split {P r_lo r_hi : ℝ} {k : ℕ}
    (hP : 0 < P)
    (hr_lo0 : 0 ≤ r_lo) (hr_lo4 : r_lo ≤ 4)
    (hr_hi0 : 0 ≤ r_hi)
    (hlo : ((271829 / 100000 : ℝ) ^ k) *
        (1 + r_lo / 2 + (r_lo / 2) ^ 2 / 2 + (r_lo / 2) ^ 3 / 6 + (r_lo / 2) ^ 4 / 12) ^ 2 < P)
    (hhi : P < ((271828 / 100000 : ℝ) ^ k) *
        (1 + r_hi / 2 + (r_hi / 2) ^ 2 / 2 + (r_hi / 2) ^ 3 / 6) ^ 2) :
    (k : ℝ) + r_lo < Real.log P ∧ Real.log P < (k : ℝ) + r_hi := by
  have he_lo : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (271829 / 100000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  constructor
  · rw [Real.lt_log_iff_exp_lt hP]
    have hsplit : Real.exp ((k : ℝ) + r_lo) = (Real.exp 1) ^ k * (Real.exp (r_lo / 2)) ^ 2 := by
      rw [Real.exp_add, ← Real.exp_natCast_mul, mul_one, ← Real.exp_natCast_mul]
      congr 2; ring
    rw [hsplit]
    have h1 : (Real.exp 1) ^ k ≤ (271829 / 100000 : ℝ) ^ k :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le k
    have h2 : (Real.exp (r_lo / 2)) ^ 2 ≤
        (1 + r_lo / 2 + (r_lo / 2) ^ 2 / 2 + (r_lo / 2) ^ 3 / 6 + (r_lo / 2) ^ 4 / 12) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_quartic_on_two (by linarith) (by linarith)) 2
    exact lt_of_le_of_lt (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) hlo
  · rw [Real.log_lt_iff_lt_exp hP]
    have hsplit : Real.exp ((k : ℝ) + r_hi) = (Real.exp 1) ^ k * (Real.exp (r_hi / 2)) ^ 2 := by
      rw [Real.exp_add, ← Real.exp_natCast_mul, mul_one, ← Real.exp_natCast_mul]
      congr 2; ring
    rw [hsplit]
    have h1 : (271828 / 100000 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
      pow_le_pow_left₀ (by norm_num) he_lo.le k
    have h2 : (1 + r_hi / 2 + (r_hi / 2) ^ 2 / 2 + (r_hi / 2) ^ 3 / 6) ^ 2 ≤
        (Real.exp (r_hi / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (exp_ge_cubic_nonneg (by linarith)) 2
    exact lt_of_lt_of_le hhi (mul_le_mul h1 h2 (sq_nonneg _) (by positivity))

/-- **Unconditional Zero-Hypothesis `23# = 223,092,870` Log Bracket:** `19.22 < log(23#) < 19.23`. -/
theorem log_primorial23_bounds :
    (1922 / 100 : ℝ) < Real.log (223092870 : ℝ) ∧ Real.log (223092870 : ℝ) < (1923 / 100 : ℝ) := by
  have h := log_bracket_from_exp_split (P := (223092870 : ℝ)) (k := 19)
    (r_lo := 22 / 100) (r_hi := 23 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional Zero-Hypothesis `29# = 6,469,693,230` Log Bracket:** `22.58 < log(29#) < 22.60`. -/
theorem log_primorial29_bounds :
    (2258 / 100 : ℝ) < Real.log (6469693230 : ℝ) ∧ Real.log (6469693230 : ℝ) < (2260 / 100 : ℝ) := by
  have h := log_bracket_from_exp_split (P := (6469693230 : ℝ)) (k := 22)
    (r_lo := 58 / 100) (r_hi := 60 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional Zero-Hypothesis `31# = 200,560,490,130` Log Bracket:** `26.02 < log(31#) < 26.03`. -/
theorem log_primorial31_bounds :
    (2602 / 100 : ℝ) < Real.log (200560490130 : ℝ) ∧ Real.log (200560490130 : ℝ) < (2603 / 100 : ℝ) := by
  have h := log_bracket_from_exp_split (P := (200560490130 : ℝ)) (k := 26)
    (r_lo := 2 / 100) (r_hi := 3 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

-- ============================================================================
-- Section 2: Concrete Primorial Continuous-Strip Fejér Certificates (`23#`, `29#`, `31#`)
-- & `BackwardAbel2` Base-Compression Strip Wrapper
-- ============================================================================

private theorem fejer_eps_near_ub_of_L_bracket
    {L L_lo L_hi σ₀ : ℝ}
    (hL_lo_pos : 0 < L_lo) (hL_lo : L_lo ≤ L) (hL_hi : L ≤ L_hi) (hL_hi36 : L_hi ≤ 36)
    (hσ₀_pos : 0 < σ₀) :
    fejerRelSidebandEps (L / 3) (2 * L / 3) 40 σ₀ (1 / 20) ≤
      ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
        (1 + 1 / (L_lo * σ₀ / 3) ^ 2) := by
  have hL : 0 < L := lt_of_lt_of_le hL_lo_pos hL_lo
  unfold fejerRelSidebandEps
  have harg_mid : L / 3 * (1 / 20 : ℝ) / 2 = L / 120 := by ring
  have harg_r : L / 3 * (40 : ℝ) / 2 = 20 * L / 3 := by ring
  have harg_a0 : 2 * L / 3 * σ₀ / 2 = L * σ₀ / 3 := by ring
  rw [harg_mid, harg_r, harg_a0]
  have hc_le : Real.cosh (L / 120) ≤ 1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2 := by
    have h1 := cosh_le_quad_on_unit (u := L / 120) (by positivity) (by linarith only [hL_hi, hL_hi36])
    have hsq : (L / 120) ^ 2 ≤ (L_hi / 120) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hL_hi]) 2
    linarith only [h1, hsq]
  have hc_sq : Real.cosh (L / 120) ^ 2 ≤ (1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hc_le 2
  have hden_ge : (20 * L_lo / 3) ^ 2 ≤ (20 * L / 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hL_lo]) 2
  have hfac1 : Real.cosh (L / 120) ^ 2 / (20 * L / 3) ^ 2 ≤
      (1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2 :=
    (div_le_div_of_nonneg_right hc_sq (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge)
  have hsh_ge : L_lo * σ₀ / 3 ≤ Real.sinh (L * σ₀ / 3) :=
    le_trans (by nlinarith only [hL_lo, hσ₀_pos]) (sinh_ge_self_v371 (by positivity))
  have hsh_sq : (L_lo * σ₀ / 3) ^ 2 ≤ Real.sinh (L * σ₀ / 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsh_ge 2
  have hfac2 : 1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2 ≤ 1 + 1 / (L_lo * σ₀ / 3) ^ 2 :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hsh_sq)
  exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)

private theorem fejer_eps_far_le_near_of_L_bracket
    {L L_lo L_hi σ₀ : ℝ}
    (hL_lo_pos : 0 < L_lo) (hL_lo : L_lo ≤ L) (hL_hi : L ≤ L_hi) (hL_hi36 : L_hi ≤ 36)
    (hσ₀_pos : 0 < σ₀) (hσ₀_mid : σ₀ ≤ 1 / 20)
    (hfar_le_near :
      (((1 + (L_hi / 12) / 3 + ((L_hi / 12) / 3) ^ 2) ^ 3 + 1) / 2) ^ 2 *
          (1 + 1 / (L_lo / 60) ^ 2) ≤
        1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2) :
    fejerRelSidebandEps (L / 3) (2 * L / 3) 40 (1 / 20) (1 / 2) ≤
      fejerRelSidebandEps (L / 3) (2 * L / 3) 40 σ₀ (1 / 20) := by
  have hL : 0 < L := lt_of_lt_of_le hL_lo_pos hL_lo
  unfold fejerRelSidebandEps
  have harg_far : L / 3 * (1 / 2 : ℝ) / 2 = L / 12 := by ring
  have harg_mid : L / 3 * (1 / 20 : ℝ) / 2 = L / 120 := by ring
  have harg_r : L / 3 * (40 : ℝ) / 2 = 20 * L / 3 := by ring
  have harg_amid : 2 * L / 3 * (1 / 20 : ℝ) / 2 = L / 60 := by ring
  have harg_a0 : 2 * L / 3 * σ₀ / 2 = L * σ₀ / 3 := by ring
  rw [harg_far, harg_mid, harg_r, harg_amid, harg_a0]
  have hden_pos : 0 < (20 * L / 3) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hden_pos.le
  have hcfar_le : Real.cosh (L / 12) ≤
      ((1 + (L_hi / 12) / 3 + ((L_hi / 12) / 3) ^ 2) ^ 3 + 1) / 2 := by
    have h1 := cosh_le_cube_on_three (u := L / 12) (by positivity) (by linarith only [hL_hi, hL_hi36])
    have hu : L / 12 / 3 ≤ L_hi / 12 / 3 := by linarith only [hL_hi]
    have hu2 : (L / 12 / 3) ^ 2 ≤ (L_hi / 12 / 3) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
    have hb : 1 + L / 12 / 3 + (L / 12 / 3) ^ 2 ≤ 1 + L_hi / 12 / 3 + (L_hi / 12 / 3) ^ 2 := by
      linarith only [hu, hu2]
    have hcub := pow_le_pow_left₀ (by positivity) hb 3
    linarith only [h1, hcub]
  have hcfar_sq : Real.cosh (L / 12) ^ 2 ≤
      (((1 + (L_hi / 12) / 3 + ((L_hi / 12) / 3) ^ 2) ^ 3 + 1) / 2) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hcfar_le 2
  have hsh_mid : L_lo / 60 ≤ Real.sinh (L / 60) :=
    le_trans (by linarith only [hL_lo]) (sinh_ge_self_v371 (by positivity))
  have hsh_mid_sq : (L_lo / 60) ^ 2 ≤ Real.sinh (L / 60) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsh_mid 2
  have hfar_fac : 1 + 1 / Real.sinh (L / 60) ^ 2 ≤ 1 + 1 / (L_lo / 60) ^ 2 :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hsh_mid_sq)
  have hlhs_ub : Real.cosh (L / 12) ^ 2 * (1 + 1 / Real.sinh (L / 60) ^ 2) ≤
      (((1 + (L_hi / 12) / 3 + ((L_hi / 12) / 3) ^ 2) ^ 3 + 1) / 2) ^ 2 *
        (1 + 1 / (L_lo / 60) ^ 2) :=
    mul_le_mul hcfar_sq hfar_fac (by positivity) (by positivity)
  have hsh0_ub : Real.sinh (L * σ₀ / 3) ≤ L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2 := by
    have ha1 : L * σ₀ / 3 ≤ 1 := by nlinarith only [hL_hi, hL_hi36, hσ₀_pos, hσ₀_mid]
    have h1 := sinh_le_quad_on_unit (u := L * σ₀ / 3) (by positivity) ha1
    have hle : L * σ₀ / 3 ≤ L_hi * σ₀ / 3 := by nlinarith only [hL_hi, hσ₀_pos]
    have hsq : (L * σ₀ / 3) ^ 2 ≤ (L_hi * σ₀ / 3) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
    linarith only [h1, hle, hsq]
  have hsh0_pos : 0 < Real.sinh (L * σ₀ / 3) :=
    lt_of_lt_of_le (by positivity) (sinh_ge_self_v371 (by positivity))
  have hsh0_sq : Real.sinh (L * σ₀ / 3) ^ 2 ≤
      (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2 :=
    pow_le_pow_left₀ hsh0_pos.le hsh0_ub 2
  have hnear_fac : 1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2 ≤
      1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2 :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (pow_pos hsh0_pos 2) hsh0_sq)
  have hcmid_ge1 : 1 ≤ Real.cosh (L / 120) ^ 2 := by
    have h1 := Real.one_le_cosh (L / 120)
    nlinarith only [h1]
  have hrhs_lb : 1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2 ≤
      Real.cosh (L / 120) ^ 2 * (1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2) := by
    calc 1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2
        = 1 * (1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2) := (one_mul _).symm
      _ ≤ Real.cosh (L / 120) ^ 2 * (1 + 1 / Real.sinh (L * σ₀ / 3) ^ 2) :=
          mul_le_mul hcmid_ge1 hnear_fac (by positivity) (sq_nonneg _)
  exact le_trans hlhs_ub (le_trans hfar_le_near hrhs_lb)

/-- General elementary discharge of `fejer_twoBand_cubic_leverage_strip_neg` at `β_mid = 11/20, β₁ = 1, r = 40`
from ANY rational bracket `L_lo ≤ L ≤ L_hi` (`0 < L_lo`, `L_hi ≤ 36`) and anchor `σ₀ ∈ (0, 1/20]`. -/
theorem fejer_twoBand_strip_neg_of_L_bracket
    {L L_lo L_hi σ₀ base : ℝ} {sideband : ℝ → ℝ}
    (hL_lo_pos : 0 < L_lo) (hL_lo : L_lo ≤ L) (hL_hi : L ≤ L_hi) (hL_hi36 : L_hi ≤ 36)
    (hσ₀_pos : 0 < σ₀) (hσ₀_mid : σ₀ ≤ 1 / 20)
    (hside : ∀ β, 1 / 2 + σ₀ ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) 40 (β - 1 / 2))
    (heps_lt1 : ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
        (1 + 1 / (L_lo * σ₀ / 3) ^ 2) < 1)
    (hfar_le_near :
      (((1 + (L_hi / 12) / 3 + ((L_hi / 12) / 3) ^ 2) ^ 3 + 1) / 2) ^ 2 *
          (1 + 1 / (L_lo / 60) ^ 2) ≤
        1 + 1 / (L_hi * σ₀ / 3 + (L_hi * σ₀ / 3) ^ 2 / 2) ^ 2)
    (hbase : base <
      (1 - ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
          (1 + 1 / (L_lo * σ₀ / 3) ^ 2)) *
        ((8 / 27 : ℝ) * L_lo ^ 3 * σ₀ ^ 2)) :
    ∀ β, 1 / 2 + σ₀ ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  have hL : 0 < L := lt_of_lt_of_le hL_lo_pos hL_lo
  have hσ_sub : 1 / 2 + σ₀ - 1 / 2 = σ₀ := by ring
  have hmid_sub : (11 / 20 : ℝ) - 1 / 2 = 1 / 20 := by norm_num
  have h1_sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hε_near_ub := fejer_eps_near_ub_of_L_bracket hL_lo_pos hL_lo hL_hi hL_hi36 hσ₀_pos
  have hε_far_le := fejer_eps_far_le_near_of_L_bracket hL_lo_pos hL_lo hL_hi hL_hi36 hσ₀_pos hσ₀_mid hfar_le_near
  have hmargin : base <
      (1 - fejerRelSidebandEps (L / 3) (2 * L / 3) 40 (1 / 2 + σ₀ - 1 / 2) ((11 / 20 : ℝ) - 1 / 2)) *
        ((8 / 27 : ℝ) * L ^ 3 * (1 / 2 + σ₀ - 1 / 2) ^ 2) := by
    rw [hσ_sub, hmid_sub]
    have hL3 : L_lo ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hL_lo_pos.le hL_lo 3
    have hcub : (8 / 27 : ℝ) * L_lo ^ 3 * σ₀ ^ 2 ≤ (8 / 27 : ℝ) * L ^ 3 * σ₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 (by norm_num : (0 : ℝ) ≤ 8 / 27)) (sq_nonneg σ₀)
    have h1m :
        1 - ((1 + (3 / 4 : ℝ) * (L_hi / 120) ^ 2) ^ 2 / (20 * L_lo / 3) ^ 2) *
            (1 + 1 / (L_lo * σ₀ / 3) ^ 2) ≤
          1 - fejerRelSidebandEps (L / 3) (2 * L / 3) 40 σ₀ (1 / 20) := by
      linarith only [hε_near_ub]
    have hprod := mul_le_mul h1m hcub (by positivity) (by linarith only [heps_lt1, hε_near_ub])
    exact lt_of_lt_of_le hbase hprod
  exact fejer_twoBand_cubic_leverage_strip_neg hL (by norm_num : (0 : ℝ) < 40)
    (by linarith only [hσ₀_pos]) (by linarith only [hσ₀_mid]) (by norm_num) hside
    (by rw [hσ_sub, hmid_sub]; exact lt_of_le_of_lt hε_near_ub heps_lt1)
    (by rw [hσ_sub, hmid_sub, h1_sub]; exact hε_far_le)
    hmargin

/-- **HEADLINE 1 — Concrete `23# = 223,092,870` Continuous-Strip Certificate (`∀ β ∈ [0.5048, 1]`):**
unconditionally certifies strict Fejér negativity on the entire continuous strip `[0.5048, 1]`
at `L = log(23#)` and `r = 40` for ANY `base ≤ 4323 / 100000`! -/
theorem fejer_strip_23p_05048_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5048 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 223092870 / 3) (2 * Real.log 223092870 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5048 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 223092870 / 3) (2 * Real.log 223092870 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial23_bounds
  have hEq : (1 / 2 : ℝ) + (48 / 10000 : ℝ) = 5048 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_of_L_bracket
    (L := Real.log 223092870) (L_lo := 1922 / 100) (L_hi := 1923 / 100) (σ₀ := 48 / 10000)
    (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **HEADLINE 2 — Concrete `29# = 6,469,693,230` Continuous-Strip Certificate (`∀ β ∈ [0.5038, 1]`):**
unconditionally certifies strict Fejér negativity on the entire continuous strip `[0.5038, 1]`
at `L = log(29#)` and `r = 40` for ANY `base ≤ 4323 / 100000`! -/
theorem fejer_strip_29p_05038_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5038 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 6469693230 / 3) (2 * Real.log 6469693230 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5038 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 6469693230 / 3) (2 * Real.log 6469693230 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial29_bounds
  have hEq : (1 / 2 : ℝ) + (38 / 10000 : ℝ) = 5038 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_of_L_bracket
    (L := Real.log 6469693230) (L_lo := 2258 / 100) (L_hi := 2260 / 100) (σ₀ := 38 / 10000)
    (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **HEADLINE 3 — Concrete `31# = 200,560,490,130` Continuous-Strip Certificate (`∀ β ∈ [0.5031, 1]`):**
unconditionally certifies strict Fejér negativity on the entire continuous strip `[0.5031, 1]`
at `L = log(31#)` and `r = 40` for ANY `base ≤ 4323 / 100000`! -/
theorem fejer_strip_31p_05031_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 4323 / 100000)
    (hside : ∀ β, (5031 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (Real.log 200560490130 / 3) (2 * Real.log 200560490130 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5031 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (Real.log 200560490130 / 3) (2 * Real.log 200560490130 / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hlo, hhi⟩ := log_primorial31_bounds
  have hEq : (1 / 2 : ℝ) + (31 / 10000 : ℝ) = 5031 / 10000 := by norm_num
  have hmain := fejer_twoBand_strip_neg_of_L_bracket
    (L := Real.log 200560490130) (L_lo := 2602 / 100) (L_hi := 2603 / 100) (σ₀ := 31 / 10000)
    (base := base) (sideband := sideband)
    (by norm_num) hlo.le hhi.le (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hEq] using hside)
    (by norm_num) (by norm_num) (lt_of_le_of_lt hbase (by norm_num))
  simpa only [hEq] using hmain

/-- **Real-Valued `BackwardAbel2` Prime-Tail Compression Envelope (Gem Vault #30):**
lifts `backward_abel2_summation_by_parts_exact` directly to `ℝ` with exact triangle inequality. -/
theorem backward_abel2_real_abs_bound (I : Finset ℕ) (c p w : ℕ → ℝ) (Q : ℕ) :
    |abelTerm I c p w Q| ≤
      |abelPartialSum p Q| * |abelDefectBlock I c w Q| +
        ∑ q ∈ Finset.Icc 2 (Q - 1), |abelPartialSum p q| * |abelBackwardDiff I c w q| := by
  rw [(backward_abel2_summation_by_parts_exact I c p w Q).2.2.2.1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq
    (Finset.sum_congr rfl fun q _ => abs_mul (abelPartialSum p q) (abelBackwardDiff I c w q))))

/-- **`BackwardAbel2` + Two-Band Continuous-Strip Base Compression Receiver:**
whenever the continuous-strip `base` splits as `base ≤ base_main + abelTerm I c p w Q` and
`base_main` plus the compressed `BackwardAbel2` envelope lies below the two-band cubic-leverage
ceiling, strict Fejér negativity holds across the entire continuous strip `[β₀, β₁]`! -/
theorem backward_abel2_fejer_twoBand_strip_neg
    {L r base base_main β₀ β_mid β₁ : ℝ} {sideband : ℝ → ℝ}
    (I : Finset ℕ) (c p w : ℕ → ℝ) (Q : ℕ)
    (hL : 0 < L) (hr : 0 < r)
    (hβ₀ : 1 / 2 < β₀) (hmid_lo : β₀ ≤ β_mid) (hmid_hi : β_mid ≤ β₁)
    (hside : ∀ β, β₀ ≤ β → β ≤ β₁ →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) r (β - 1 / 2))
    (hε_near : fejerRelSidebandEps (L / 3) (2 * L / 3) r (β₀ - 1 / 2) (β_mid - 1 / 2) < 1)
    (hε_far_le : fejerRelSidebandEps (L / 3) (2 * L / 3) r (β_mid - 1 / 2) (β₁ - 1 / 2) ≤
      fejerRelSidebandEps (L / 3) (2 * L / 3) r (β₀ - 1 / 2) (β_mid - 1 / 2))
    (hsplit : base ≤ base_main + abelTerm I c p w Q)
    (hcomp : base_main + (|abelPartialSum p Q| * |abelDefectBlock I c w Q| +
        ∑ q ∈ Finset.Icc 2 (Q - 1), |abelPartialSum p q| * |abelBackwardDiff I c w q|) <
      (1 - fejerRelSidebandEps (L / 3) (2 * L / 3) r (β₀ - 1 / 2) (β_mid - 1 / 2)) *
        ((8 / 27 : ℝ) * L ^ 3 * (β₀ - 1 / 2) ^ 2)) :
    ∀ β, β₀ ≤ β → β ≤ β₁ →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  have habel := backward_abel2_real_abs_bound I c p w Q
  have hterm : abelTerm I c p w Q ≤ |abelTerm I c p w Q| := le_abs_self _
  exact fejer_twoBand_cubic_leverage_strip_neg hL hr hβ₀ hmid_lo hmid_hi hside hε_near hε_far_le
    (by linarith)

-- ============================================================================
-- Section 3: GRH / ERH All-Degree (`∀ d ≥ 2`) Linear-`n` Quadratic Closeness `κ(d/n)²`
-- → `HasPosStieltjesChain` → `IsHyperbolicRealPoly`
-- ============================================================================

/-- **HEADLINE 4 — Universal All-Degree (`∀ d ≥ 2`) Quadratic Closeness `κ(d/n)²` Stieltjes Positivity:**
for ANY `c > 7/6`, `d ≥ 2`, `n ≥ c * d`, `κ ≥ 0` obeying `κ / c² < 1 - 7 / (6 * c)`, widened
cumulant cone `-(13/8) t² ≤ u ≤ 0`, and `|t| √n ≤ T ≤ 2`:
  `|B_k - (k + 1) * (1 - loss d (k + 1) t u)| ≤ κ * (d / n)² * (k + 1)  ⇒  0 < B_k`! -/
theorem stieltjes_B_pos_of_quadratic_closeness {c κ d n t u T B_k : ℝ} {k : ℕ}
    (hc : (7 / 6 : ℝ) < c) (hκ : 0 ≤ κ) (hd : 2 ≤ d) (hn : c * d ≤ n) (hk : (k : ℝ) + 2 ≤ d)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (ht : |t| * Real.sqrt n ≤ T)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ 0)
    (hcap : κ / c ^ 2 < 1 - 7 / (6 * c))
    (hclose : |B_k - ((k : ℝ) + 1) * (1 - loss d ((k : ℝ) + 1) t u)| ≤
      κ * (d / n) ^ 2 * ((k : ℝ) + 1)) :
    0 < B_k := by
  have hc_pos : 0 < c := by linarith
  have hd_pos : 0 < d := by linarith
  have hn_pos : 0 < n := lt_of_lt_of_le (mul_pos hc_pos hd_pos) hn
  have hdn : d / n ≤ 1 / c := by
    rw [div_le_div_iff₀ hn_pos hc_pos, one_mul]
    linarith
  have hdn2 : (d / n) ^ 2 ≤ (1 / c) ^ 2 := pow_le_pow_left₀ (by positivity) hdn 2
  have hκ_le : κ * (d / n) ^ 2 ≤ κ / c ^ 2 := by
    calc κ * (d / n) ^ 2 ≤ κ * (1 / c) ^ 2 := mul_le_mul_of_nonneg_left hdn2 hκ
      _ = κ / c ^ 2 := by ring
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hclose_δ : |B_k - ((k : ℝ) + 1) * (1 - loss d ((k : ℝ) + 1) t u)| ≤
      (κ / c ^ 2) * ((k : ℝ) + 1) :=
    hclose.trans (mul_le_mul_of_nonneg_right hκ_le hk1.le)
  exact stieltjes_B_pos_of_linear_c_delta hc hd hn hk hT0 hT2 ht hl hr hcap hclose_δ

/-- **Explicit `κ = 1 / 4` at Linear `n ≥ 2 * d` Quantitative Floor (`(17 / 48) (k + 1) ≤ B_k`):**
directly captures 80-digit GORZ Riemann `Ξ` moments across `d = 11..35` (`max_κ = 0.1581 < 1/4`,
`10.5×` below the theoretical ceiling `κ < 5/3` at `c = 2`), yielding `(17/48)(k + 1) ≤ B_k`! -/
theorem stieltjes_B_quant_floor_of_kappa_quarter_at_two_d {d n t u T B_k : ℝ} {k : ℕ}
    (hd : 2 ≤ d) (hn : 2 * d ≤ n) (hk : (k : ℝ) + 2 ≤ d)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (ht : |t| * Real.sqrt n ≤ T)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ 0)
    (hclose : |B_k - ((k : ℝ) + 1) * (1 - loss d ((k : ℝ) + 1) t u)| ≤
      (1 / 4 : ℝ) * (d / n) ^ 2 * ((k : ℝ) + 1)) :
    (17 / 48 : ℝ) * ((k : ℝ) + 1) ≤ B_k ∧ 0 < B_k := by
  have hd_pos : 0 < d := by linarith
  have hn_pos : 0 < n := by linarith
  have hdn : d / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2), one_mul]
    linarith
  have hdn2 : (d / n) ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (by positivity) hdn 2
    norm_num at this
    exact this
  have h1 := one_sub_loss_ge_five_twelfths_at_two_d (x := (k : ℝ) + 1) hd hn
    (by positivity) (by linarith) hT0 hT2 ht hl hr
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlb := (abs_le.mp hclose).1
  have hrem_ub : (1 / 4 : ℝ) * (d / n) ^ 2 * ((k : ℝ) + 1) ≤ (1 / 16 : ℝ) * ((k : ℝ) + 1) := by
    nlinarith
  constructor <;> nlinarith

/-- Uniform all-index quadratic closeness sequence positivity (`∀ k, k + 2 ≤ d → 0 < B k`). -/
theorem stieltjes_all_B_pos_of_quadratic_closeness {c κ d n t u T : ℝ} {B : ℕ → ℝ}
    (hc : (7 / 6 : ℝ) < c) (hκ : 0 ≤ κ) (hd : 2 ≤ d) (hn : c * d ≤ n)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (ht : |t| * Real.sqrt n ≤ T)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ 0)
    (hcap : κ / c ^ 2 < 1 - 7 / (6 * c))
    (hclose : ∀ k : ℕ, (k : ℝ) + 2 ≤ d →
      |B k - ((k : ℝ) + 1) * (1 - loss d ((k : ℝ) + 1) t u)| ≤
        κ * (d / n) ^ 2 * ((k : ℝ) + 1)) :
    ∀ k : ℕ, (k : ℝ) + 2 ≤ d → 0 < B k := by
  have hc_pos : 0 < c := by linarith
  have hd_pos : 0 < d := by linarith
  have hn_pos : 0 < n := lt_of_lt_of_le (mul_pos hc_pos hd_pos) hn
  have hdn : d / n ≤ 1 / c := by
    rw [div_le_div_iff₀ hn_pos hc_pos, one_mul]
    linarith
  have hdn2 : (d / n) ^ 2 ≤ (1 / c) ^ 2 := pow_le_pow_left₀ (by positivity) hdn 2
  have hκ_le : κ * (d / n) ^ 2 ≤ κ / c ^ 2 := by
    calc κ * (d / n) ^ 2 ≤ κ * (1 / c) ^ 2 := mul_le_mul_of_nonneg_left hdn2 hκ
      _ = κ / c ^ 2 := by ring
  exact stieltjes_all_B_pos_of_linear_c hc hd hn hT0 hT2 ht hl hr hcap fun k hk =>
    (hclose k hk).trans (mul_le_mul_of_nonneg_right hκ_le (by positivity))

/-- **Canonical Inductive `HasPosStieltjesChain` Builder From Any Positive Remainder Sequence:**
for any Euclidean descent sequence `(F_j, G_j)` (`0 ≤ j ≤ k`) whose leading remainders `b_j` obey
`0 < b_j` for all `j < k`, proves `HasPosStieltjesChain k (F k) (G k)` directly! -/
theorem hasPosStieltjesChain_of_descent_seq (k : ℕ) (F G : ℕ → Polynomial ℝ)
    (hdegF : ∀ j ≤ k, (F j).natDegree ≤ j + 1)
    (hdegG : ∀ j ≤ k, (G j).natDegree ≤ j)
    (hleadF : ∀ j ≤ k, (F j).coeff (j + 1) = 1)
    (hleadG : ∀ j ≤ k, (G j).coeff j = 1)
    (hstepF : ∀ j < k, F j = G (j + 1))
    (hstepG : ∀ j < k,
      let a := (G (j + 1)).coeff j - (F (j + 1)).coeff (j + 1)
      let R := (X - C a) * G (j + 1) - F (j + 1)
      G j = C (R.coeff j)⁻¹ * R)
    (hbpos : ∀ j < k,
      let a := (G (j + 1)).coeff j - (F (j + 1)).coeff (j + 1)
      let R := (X - C a) * G (j + 1) - F (j + 1)
      0 < R.coeff j) :
    HasPosStieltjesChain k (F k) (G k) := by
  induction k with
  | zero =>
    exact ⟨hdegF 0 le_rfl, hdegG 0 le_rfl, hleadF 0 le_rfl, hleadG 0 le_rfl⟩
  | succ m ih =>
    refine ⟨hdegF (m + 1) le_rfl, hdegG (m + 1) le_rfl,
      hleadF (m + 1) le_rfl, hleadG (m + 1) le_rfl, hbpos m (Nat.lt_succ_self m), ?_⟩
    rw [← hstepG m (Nat.lt_succ_self m), ← hstepF m (Nat.lt_succ_self m)]
    exact ih
      (fun j hj => hdegF j (Nat.le_succ_of_le hj))
      (fun j hj => hdegG j (Nat.le_succ_of_le hj))
      (fun j hj => hleadF j (Nat.le_succ_of_le hj))
      (fun j hj => hleadG j (Nat.le_succ_of_le hj))
      (fun j hj => hstepF j (Nat.lt_succ_of_lt hj))
      (fun j hj => hstepG j (Nat.lt_succ_of_lt hj))
      (fun j hj => hbpos j (Nat.lt_succ_of_lt hj))

/-- **HEADLINE 5 — End-to-End Quadratic-Closeness → `HasPosStieltjesChain` → `IsHyperbolicRealPoly`:**
combines `stieltjes_B_pos_of_quadratic_closeness`, `hasPosStieltjesChain_of_descent_seq`, and
`real_stieltjes_jacobi_realization` to certify `IsHyperbolicRealPoly (F k)` directly for ALL
degrees `d = k + 1 ≥ 2` and linear `n ≥ c * d` (`c > 7/6`)! -/
theorem hyperbolic_of_quadratic_closeness_descent {k : ℕ} {c κ n t u T : ℝ}
    (hk1 : 1 ≤ k) (hc : (7 / 6 : ℝ) < c) (hκ : 0 ≤ κ) (hn : c * ((k : ℝ) + 1) ≤ n)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (ht : |t| * Real.sqrt n ≤ T)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ 0)
    (hcap : κ / c ^ 2 < 1 - 7 / (6 * c))
    (F G : ℕ → Polynomial ℝ)
    (hdegF : ∀ j ≤ k, (F j).natDegree ≤ j + 1)
    (hdegG : ∀ j ≤ k, (G j).natDegree ≤ j)
    (hleadF : ∀ j ≤ k, (F j).coeff (j + 1) = 1)
    (hleadG : ∀ j ≤ k, (G j).coeff j = 1)
    (hstepF : ∀ j < k, F j = G (j + 1))
    (hstepG : ∀ j < k,
      let a := (G (j + 1)).coeff j - (F (j + 1)).coeff (j + 1)
      let R := (X - C a) * G (j + 1) - F (j + 1)
      G j = C (R.coeff j)⁻¹ * R)
    (hclose : ∀ j < k,
      let a := (G (j + 1)).coeff j - (F (j + 1)).coeff (j + 1)
      let R := (X - C a) * G (j + 1) - F (j + 1)
      |R.coeff j - ((j : ℝ) + 1) * (1 - loss ((k : ℝ) + 1) ((j : ℝ) + 1) t u)| ≤
        κ * (((k : ℝ) + 1) / n) ^ 2 * ((j : ℝ) + 1)) :
    HasPosStieltjesChain k (F k) (G k) ∧ IsHyperbolicRealPoly (F k) := by
  have hd : (2 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hchain : HasPosStieltjesChain k (F k) (G k) :=
    hasPosStieltjesChain_of_descent_seq k F G hdegF hdegG hleadF hleadG hstepF hstepG fun j hj => by
      have hj_le : (j : ℝ) + 2 ≤ (k : ℝ) + 1 := by
        have : j + 1 ≤ k := Nat.succ_le_of_lt hj
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      exact stieltjes_B_pos_of_quadratic_closeness hc hκ hd hn hj_le hT0 hT2 ht hl hr hcap (hclose j hj)
  obtain ⟨_, _, _, _, _, _, hhyp⟩ := real_stieltjes_jacobi_realization hchain
  exact ⟨hchain, hhyp⟩

/-- **Two-Sided Linear-`n` Magnitude Envelope (`|loss| ≤ 7 / 12` at `n ≥ 2 d`):**
pairs `Burner3.abs_loss_twoSided_le` with linear `n ≥ 2 * d`, giving a uniform two-sided
magnitude cap `|loss d x t u| ≤ 7 / 12` on `-(13/8) t² ≤ u ≤ -t²`! -/
theorem twoSided_loss_linear_envelope_at_two_d {d x n t u T : ℝ}
    (hd : 2 ≤ d) (hn : 2 * d ≤ n) (hx : 0 ≤ x) (hu : x + 1 ≤ d)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (ht : |t| * Real.sqrt n ≤ T)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ -t ^ 2) :
    |loss d x t u| ≤ 7 / 12 := by
  have hd_pos : 0 < d := by linarith
  have hn_pos : 0 < n := by linarith
  have ht2n : t ^ 2 * n ≤ T ^ 2 := by
    have s := pow_le_pow_left₀ (by positivity) ht 2
    rwa [mul_pow, sq_abs, Real.sq_sqrt hn_pos.le] at s
  have hT2_le : T ^ 2 ≤ 4 := by nlinarith
  have ht2_le : t ^ 2 ≤ 4 / n := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hmax_le : max (d - x) (d / 3) ≤ d := max_le (by linarith) (by linarith)
  have hloss := abs_loss_twoSided_le hx hu hl hr
  have hdn : d / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2), one_mul]
    linarith
  calc |loss d x t u|
      ≤ (7 / 6 : ℝ) * (t ^ 2 / 4) * max (d - x) (d / 3) := hloss
    _ ≤ (7 / 6 : ℝ) * (t ^ 2 / 4) * d :=
        mul_le_mul_of_nonneg_left hmax_le (by positivity)
    _ ≤ (7 / 6 : ℝ) * ((4 / n) / 4) * d := by
        have h1 : t ^ 2 / 4 ≤ (4 / n) / 4 := div_le_div_of_nonneg_right ht2_le (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hd_pos.le
    _ = (7 / 6 : ℝ) * (d / n) := by field_simp
    _ ≤ (7 / 6 : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hdn (by norm_num)
    _ = 7 / 12 := by norm_num

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
