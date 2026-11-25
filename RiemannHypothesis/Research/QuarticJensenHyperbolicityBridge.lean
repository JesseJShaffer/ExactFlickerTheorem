module

public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge

open Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH17b.1`): UNIVERSAL 3-POINT QUARTIC HYPERBOLICITY ENGINE
-- ============================================================================

/-- Exact evaluation formula for any degree-4 real polynomial `P : Polynomial ℝ`. -/
private theorem eval_deg4_eq {P : Polynomial ℝ} (hdeg : P.natDegree = 4) (t : ℝ) :
    P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 + P.coeff 3 * t ^ 3 + P.coeff 4 * t ^ 4 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 5 by linarith)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, mul_one]

/-- **Universal 3-Point Quartic Hyperbolicity Theorem:**
    Any degree-4 real polynomial `P` with positive leading coefficient `P.coeff 4 > 0` that satisfies
    `P(x1) < 0 < P(x2)` and `P(x3) < 0` at three ordered points `x1 < x2 < x3` has 4 distinct
    real roots (since `P(±M) > 0` for large `M`), hence `IsHyperbolicRealPoly P`. -/
theorem isHyperbolicRealPoly_quartic_of_three_points {P : Polynomial ℝ}
    (hdeg : P.natDegree = 4) (hlead : 0 < P.coeff 4)
    {x1 x2 x3 : ℝ} (hx12 : x1 < x2) (hx23 : x2 < x3)
    (h1 : P.eval x1 < 0) (h2 : 0 < P.eval x2) (h3 : P.eval x3 < 0) :
    IsHyperbolicRealPoly P := by
  have hne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hlead; linarith
  set B : ℝ := |P.coeff 0| + |P.coeff 1| + |P.coeff 2| + |P.coeff 3|
  set M : ℝ := max (max (|x1| + 1) (|x3| + 1)) (B / P.coeff 4 + 1)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hM_ge1 : 1 ≤ M := by
    have h1' : 1 ≤ |x1| + 1 := by linarith [abs_nonneg x1]
    exact h1'.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM_pos : 0 < M := by linarith
  have hM_gt_neg : -M < x1 := by
    have h1' : |x1| + 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hneg : -|x1| ≤ x1 := neg_abs_le x1
    linarith
  have hM_gt_x3 : x3 < M := by
    have h3' : |x3| + 1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    linarith [le_abs_self x3]
  have hM_dom : B < P.coeff 4 * M := by
    have hbm : B / P.coeff 4 + 1 ≤ M := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hbm hlead.le
    rw [mul_add, mul_div_cancel₀ _ hlead.ne', mul_one] at hmul
    linarith
  have hpos_of_abs : ∀ t : ℝ, |t| = M → 0 < P.eval t := fun t ht => by
    rw [eval_deg4_eq hdeg t]
    have ht4 : t ^ 4 = M ^ 4 := by
      have : t ^ 2 = M ^ 2 := by rw [← sq_abs t, ht]
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (M ^ 2) ^ 2 := by rw [this]
        _ = M ^ 4 := by ring
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM_ge1
    have hM2_le : M ^ 2 ≤ M ^ 3 := by nlinarith
    have hM1_le : M ≤ M ^ 3 := by nlinarith
    have h0 : |P.coeff 0| ≤ |P.coeff 0| * M ^ 3 := le_mul_of_one_le_right (abs_nonneg _) hM3
    have h1' : |P.coeff 1 * t| ≤ |P.coeff 1| * M ^ 3 := by
      rw [abs_mul, ht]; exact mul_le_mul_of_nonneg_left hM1_le (abs_nonneg _)
    have h2' : |P.coeff 2 * t ^ 2| ≤ |P.coeff 2| * M ^ 3 := by
      rw [abs_mul, abs_pow, ht]; exact mul_le_mul_of_nonneg_left hM2_le (abs_nonneg _)
    have h3' : |P.coeff 3 * t ^ 3| ≤ |P.coeff 3| * M ^ 3 := by
      rw [abs_mul, abs_pow, ht]
    have hsum : -(B * M ^ 3) ≤ P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 + P.coeff 3 * t ^ 3 := by
      dsimp only [B]
      linarith [(abs_le.mp h0).1, (abs_le.mp h1').1, (abs_le.mp h2').1, (abs_le.mp h3').1]
    have hdom3 : B * M ^ 3 < P.coeff 4 * M ^ 4 := by
      have hM3_pos : 0 < M ^ 3 := pow_pos hM_pos 3
      calc B * M ^ 3 < (P.coeff 4 * M) * M ^ 3 := mul_lt_mul_of_pos_right hM_dom hM3_pos
        _ = P.coeff 4 * M ^ 4 := by ring
    rw [ht4]; linarith
  have hPM_neg : 0 < P.eval (-M) := hpos_of_abs (-M) (by rw [abs_neg, abs_of_pos hM_pos])
  have hPM_pos : 0 < P.eval M := hpos_of_abs M (abs_of_pos hM_pos)
  let x : ℕ → ℝ := fun j =>
    match j with
    | 0 => -M
    | 1 => x1
    | 2 => x2
    | 3 => x3
    | _ => M
  refine isHyperbolicRealPoly_of_strict_sign_alternation (d := 4) hne hdeg x ?_ ?_
  · intro i hi
    rcases i with _ | _ | _ | _ | i'
    · exact hM_gt_neg
    · exact hx12
    · exact hx23
    · exact hM_gt_x3
    · exfalso; linarith
  · intro j hj
    rcases j with _ | _ | _ | _ | _ | j'
    · exact ⟨fun _ => hPM_neg, fun h => absurd rfl h⟩
    · exact ⟨fun h => by norm_num at h, fun _ => h1⟩
    · exact ⟨fun _ => h2, fun h => absurd rfl h⟩
    · exact ⟨fun h => by norm_num at h, fun _ => h3⟩
    · exact ⟨fun _ => hPM_pos, fun h => absurd rfl h⟩
    · exfalso; linarith

-- ============================================================================
-- SECTION 2 (`GRH17b.2`): EXACT LINEAR-IN-`(V2, V3, V4)` QUARTIC BRIDGE
-- ============================================================================

/-- Exact cleared-denominator polynomial parts `D_0, D_2, D_3, D_4` of the rescaled quartic
    `J^{4,n}((2N/y) x)` after multiplying by `(N + 2)(N + 4)(N + 6) / γ_n`. -/
def quarticD0 (N x : ℝ) : ℝ :=
  (N + 2) * (N + 4) * (N + 6) * (1 + 4 * x) +
    6 * N * (N + 4) * (N + 6) * x ^ 2 + 4 * N ^ 2 * (N + 6) * x ^ 3 + N ^ 3 * x ^ 4

def quarticD2 (N x : ℝ) : ℝ :=
  6 * N * (N + 4) * (N + 6) * x ^ 2 + 12 * N ^ 2 * (N + 6) * x ^ 3 + 6 * N ^ 3 * x ^ 4

def quarticD3 (N x : ℝ) : ℝ :=
  4 * N ^ 2 * x ^ 3 * (N * x + (N + 6))

def quarticD4 (N x : ℝ) : ℝ :=
  N ^ 3 * x ^ 4

/-- Exact linear-in-`(V2, V3, V4)` decomposition of `jensenPoly γ 4 n` at `X = (2 N / y) * x`. -/
theorem jensenPoly_deg4_eval_linear_decomp {γ M : ℕ → ℝ} {n : ℕ}
    (hγ : ∀ k : ℕ, k ≤ 4 → γ (n + k) = ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) * M (n + k))
    (hMn : 0 < M n) (hMn1 : 0 < M (n + 1)) (x : ℝ) :
    let N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    let V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
    (N + 2) * (N + 4) * (N + 6) / γ n *
        Polynomial.eval (2 * N / y * x) (jensenPoly γ 4 n) =
      quarticD0 N x + V2 * quarticD2 N x + V3 * quarticD3 N x + V4 * quarticD4 N x := by
  dsimp only
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set y : ℝ := M (n + 1) / M n
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hfac_pos : ∀ k : ℕ, (0 : ℝ) < (Nat.factorial k : ℝ) := fun k => Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hγn_pos : 0 < γ n := by
    have h0 := hγ 0 (by norm_num); rw [Nat.add_zero] at h0; rw [h0]
    exact mul_pos (div_pos (hfac_pos n) (hfac_pos (2 * n))) hMn
  have hratio_step : ∀ k : ℕ,
      ((Nat.factorial (k + 1) : ℝ) / (Nat.factorial (2 * (k + 1)) : ℝ)) /
        ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) =
      1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) := fun k => by
    have hf1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hf2 : (Nat.factorial (2 * (k + 1)) : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hf1, hf2]
    have h22 : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h22]
    field_simp [(hfac_pos k).ne', (hfac_pos (2 * k)).ne', (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity).ne',
      (show (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) by positivity).ne']
  have hR1 : ((Nat.factorial (n + 1) : ℝ) / (Nat.factorial (2 * (n + 1)) : ℝ)) =
      ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) / (2 * N) := by
    have h := hratio_step n
    have hne : ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) ≠ 0 :=
      (div_pos (hfac_pos n) (hfac_pos (2 * n))).ne'
    rw [div_eq_iff hne] at h; rw [h]; dsimp only [N]; ring
  have hR2 : ((Nat.factorial (n + 2) : ℝ) / (Nat.factorial (2 * (n + 2)) : ℝ)) =
      ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) / (4 * N * (N + 2)) := by
    have h := hratio_step (n + 1)
    have hne : ((Nat.factorial (n + 1) : ℝ) / (Nat.factorial (2 * (n + 1)) : ℝ)) ≠ 0 :=
      (div_pos (hfac_pos (n + 1)) (hfac_pos (2 * (n + 1)))).ne'
    rw [div_eq_iff hne] at h; rw [h, hR1]
    have hN2 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = N + 2 := by dsimp only [N]; push_cast; ring
    rw [hN2]; field_simp [hN_pos.ne', (show (0 : ℝ) < N + 2 by linarith).ne']; ring
  have hR3 : ((Nat.factorial (n + 3) : ℝ) / (Nat.factorial (2 * (n + 3)) : ℝ)) =
      ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) / (8 * N * (N + 2) * (N + 4)) := by
    have h := hratio_step (n + 2)
    have hne : ((Nat.factorial (n + 2) : ℝ) / (Nat.factorial (2 * (n + 2)) : ℝ)) ≠ 0 :=
      (div_pos (hfac_pos (n + 2)) (hfac_pos (2 * (n + 2)))).ne'
    rw [div_eq_iff hne] at h; rw [h, hR2]
    have hN4 : ((2 * (n + 2) + 1 : ℕ) : ℝ) = N + 4 := by dsimp only [N]; push_cast; ring
    rw [hN4]; field_simp [hN_pos.ne', (show (0 : ℝ) < N + 2 by linarith).ne', (show (0 : ℝ) < N + 4 by linarith).ne']; ring
  have hR4 : ((Nat.factorial (n + 4) : ℝ) / (Nat.factorial (2 * (n + 4)) : ℝ)) =
      ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) / (16 * N * (N + 2) * (N + 4) * (N + 6)) := by
    have h := hratio_step (n + 3)
    have hne : ((Nat.factorial (n + 3) : ℝ) / (Nat.factorial (2 * (n + 3)) : ℝ)) ≠ 0 :=
      (div_pos (hfac_pos (n + 3)) (hfac_pos (2 * (n + 3)))).ne'
    rw [div_eq_iff hne] at h; rw [h, hR3]
    have hN6 : ((2 * (n + 3) + 1 : ℕ) : ℝ) = N + 6 := by dsimp only [N]; push_cast; ring
    rw [hN6]; field_simp [hN_pos.ne', (show (0 : ℝ) < N + 2 by linarith).ne', (show (0 : ℝ) < N + 4 by linarith).ne',
      (show (0 : ℝ) < N + 6 by linarith).ne']; ring
  have hM1 : M (n + 1) = M n * y := by dsimp only [y]; field_simp [hMn.ne']
  have hM2 : M (n + 2) = M n * y ^ 2 * (1 + V2) := by dsimp only [V2]; field_simp [hMn.ne', hy_pos.ne']; ring
  have hM3 : M (n + 3) = M n * y ^ 3 * (1 + 3 * V2 + V3) := by dsimp only [V3]; field_simp [hMn.ne', hy_pos.ne']; ring
  have hM4 : M (n + 4) = M n * y ^ 4 * (1 + 6 * V2 + 4 * V3 + V4) := by dsimp only [V4]; field_simp [hMn.ne', hy_pos.ne']; ring
  rw [jensenPoly_eval_eq]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : (Nat.choose 4 0 : ℝ) = 1 := by rw [show Nat.choose 4 0 = 1 from rfl]; norm_num
  have hc1 : (Nat.choose 4 1 : ℝ) = 4 := by rw [show Nat.choose 4 1 = 4 from rfl]; norm_num
  have hc2 : (Nat.choose 4 2 : ℝ) = 6 := by rw [show Nat.choose 4 2 = 6 from rfl]; norm_num
  have hc3 : (Nat.choose 4 3 : ℝ) = 4 := by rw [show Nat.choose 4 3 = 4 from rfl]; norm_num
  have hc4 : (Nat.choose 4 4 : ℝ) = 1 := by rw [show Nat.choose 4 4 = 1 from rfl]; norm_num
  rw [hc0, hc1, hc2, hc3, hc4, Nat.add_zero]
  have hγ0 := hγ 0 (by norm_num); rw [Nat.add_zero] at hγ0
  have hγ1 := hγ 1 (by norm_num)
  have hγ2 := hγ 2 (by norm_num)
  have hγ3 := hγ 3 (by norm_num)
  have hγ4 := hγ 4 (by norm_num)
  rw [hγ1, hγ2, hγ3, hγ4, hγ0, hR1, hR2, hR3, hR4, hM1, hM2, hM3, hM4]
  unfold quarticD0 quarticD2 quarticD3 quarticD4
  have hf_ne : (Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) ≠ 0 :=
    (div_pos (hfac_pos n) (hfac_pos (2 * n))).ne'
  field_simp [hf_ne, hMn.ne', hy_pos.ne', hN_pos.ne', (show (0 : ℝ) < N + 2 by linarith).ne',
    (show (0 : ℝ) < N + 4 by linarith).ne', (show (0 : ℝ) < N + 6 by linarith).ne']
  ring

/-- Exact closed-form evaluation at the zero-`V_3` middle point `x_2 = -(N + 6) / N`:
    `N * (D_0 + V_2 D_2 + V_3 D_3 + V_4 D_4) = 12 (N + 2)(N + 6) - 12 (N + 6)^3 V_2 + (N + 6)^4 V_4`! -/
theorem quartic_eval_mid_point (N V2 V3 V4 : ℝ) (hN : N ≠ 0) :
    let x2 : ℝ := -(N + 6) / N
    quarticD0 N x2 + V2 * quarticD2 N x2 + V3 * quarticD3 N x2 + V4 * quarticD4 N x2 =
      ((12 * (N + 2) - 12 * (N + 6) ^ 2 * V2 + (N + 6) ^ 3 * V4) * (N + 6)) / N := by
  dsimp only; unfold quarticD0 quarticD2 quarticD3 quarticD4
  field_simp [hN]; ring

/-- Degree-4 outer-point upper-bound polynomial in `t = 1 / √N` at `x = -1 + s * t` for a given
    `(B, psiN, K3, s, isLeft)`. -/
def quarticOuterPoly (B psiN K3 s : ℝ) (isLeft : Bool) (t : ℝ) : ℝ :=
  let c0 : ℝ := (s ^ 4 - 12 * s ^ 2 + 12) + B * (6 * s ^ 2 - 12) + (B ^ 2 + psiN * B) +
    4 * K3 * B * (if isLeft then -s else s)
  let c1 : ℝ := (24 * s ^ 3 - 112 * s) + B * (-12 * s ^ 3 + 96 * s) + (B ^ 2 + psiN * B) * (-4 * s) +
    4 * K3 * B * (if isLeft then 3 * s ^ 2 - 6 else 6 - 3 * s ^ 2)
  let c2 : ℝ := (144 * s ^ 2 - 144) + B * (6 * s ^ 4 - 156 * s ^ 2 + 144) + (B ^ 2 + psiN * B) * (6 * s ^ 2) +
    4 * K3 * B * (if isLeft then -3 * s ^ 3 + 18 * s else 3 * s ^ 3 - 18 * s)
  let c3 : ℝ := 192 * s + B * (72 * s ^ 3 - 288 * s) + (B ^ 2 + psiN * B) * (-4 * s ^ 3) +
    4 * K3 * B * (if isLeft then s ^ 4 - 18 * s ^ 2 else -s ^ 4 + 18 * s ^ 2)
  let c4 : ℝ := B * (144 * s ^ 2) + (B ^ 2 + psiN * B) * s ^ 4 +
    4 * K3 * B * (if isLeft then 6 * s ^ 3 else -6 * s ^ 3)
  c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4

/-- Exact algebraic identity linking `(D_0 + V2 D_2 + V3 D_3 + V4 D_4) / N` at `x = -1 + s * t`
    to `quarticOuterPoly` (left point `s < 0` with `V3 ≤ K3 * B / N^{3/2}`). -/
private theorem quartic_outer_left_le {N V2 V3 V4 psiN K3 s : ℝ}
    (hN : 0 < N) (hs_neg : s < 0) (hs_gt6 : 6 / Real.sqrt N < -s)
    (hV4_le : N ^ 2 * V4 ≤ (N * V2) ^ 2 + psiN * (N * V2))
    (hV3_le : N * Real.sqrt N * V3 ≤ K3 * (N * V2)) :
    let t := 1 / Real.sqrt N
    let x := -1 + s * t
    (quarticD0 N x + V2 * quarticD2 N x + V3 * quarticD3 N x + V4 * quarticD4 N x) / N ≤
      quarticOuterPoly (N * V2) psiN K3 s true t := by
  dsimp only
  set r := Real.sqrt N
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hN
  have hr2 : r ^ 2 = N := Real.sq_sqrt hN.le
  set t := 1 / r
  set x := -1 + s * t
  have hx_neg : x < 0 := by
    dsimp only [x, t]
    have : s * (1 / r) < 0 := mul_neg_of_neg_of_pos hs_neg (by positivity)
    linarith
  have hlin_neg : N * x + (N + 6) < 0 := by
    dsimp only [x, t]; rw [← hr2]
    have hmul : r ^ 2 * (-1 + s * (1 / r)) + (r ^ 2 + 6) = r * s + 6 := by field_simp [hr_pos.ne']; ring
    rw [hmul]
    have : 6 < -s * r := (div_lt_iff₀ hr_pos).mp hs_gt6
    linarith
  have hD3_pos : 0 < quarticD3 N x := by
    unfold quarticD3
    have hx3 : x ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ hx_neg
    have h4 : 0 < 4 * N ^ 2 := by positivity
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h4 hx3) hlin_neg
  have hD4_nn : 0 ≤ quarticD4 N x := by unfold quarticD4; positivity
  have hV3_bd : V3 ≤ K3 * (N * V2) / (N * r) := (le_div_iff₀ (mul_pos hN hr_pos)).mpr (by linarith)
  have hV4_bd : V4 ≤ ((N * V2) ^ 2 + psiN * (N * V2)) / N ^ 2 := (le_div_iff₀ (sq_pos_of_pos hN)).mpr (by linarith)
  have hstep : quarticD0 N x + V2 * quarticD2 N x + V3 * quarticD3 N x + V4 * quarticD4 N x ≤
      quarticD0 N x + V2 * quarticD2 N x + (K3 * (N * V2) / (N * r)) * quarticD3 N x +
        (((N * V2) ^ 2 + psiN * (N * V2)) / N ^ 2) * quarticD4 N x := by
    have h3 := mul_le_mul_of_nonneg_right hV3_bd hD3_pos.le
    have h4 := mul_le_mul_of_nonneg_right hV4_bd hD4_nn
    linarith
  refine (div_le_div_of_nonneg_right hstep hN.le).trans_eq ?_
  unfold quarticD0 quarticD2 quarticD3 quarticD4 quarticOuterPoly
  simp only [↓reduceIte]
  dsimp only [x, t]
  rw [← hr2]
  field_simp [hr_pos.ne']; ring

/-- Exact algebraic identity linking `(D_0 + V2 D_2 + V3 D_3 + V4 D_4) / N` at `x = -1 + s * t`
    to `quarticOuterPoly` (right point `s > 0` with `V3 ≥ -K3 * B / N^{3/2}`). -/
private theorem quartic_outer_right_le {N V2 V3 V4 psiN K3 s : ℝ}
    (hN : 0 < N) (hs_pos : 0 < s) (hs_lt_r : s < Real.sqrt N)
    (hV4_le : N ^ 2 * V4 ≤ (N * V2) ^ 2 + psiN * (N * V2))
    (hV3_ge : -(K3 * (N * V2)) ≤ N * Real.sqrt N * V3) :
    let t := 1 / Real.sqrt N
    let x := -1 + s * t
    (quarticD0 N x + V2 * quarticD2 N x + V3 * quarticD3 N x + V4 * quarticD4 N x) / N ≤
      quarticOuterPoly (N * V2) psiN K3 s false t := by
  dsimp only
  set r := Real.sqrt N
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hN
  have hr2 : r ^ 2 = N := Real.sq_sqrt hN.le
  set t := 1 / r
  set x := -1 + s * t
  have hx_neg : x < 0 := by
    dsimp only [x, t]
    have hst : s * (1 / r) < 1 := by rw [mul_one_div, div_lt_one hr_pos]; exact hs_lt_r
    linarith
  have hlin_pos : 0 < N * x + (N + 6) := by
    dsimp only [x, t]; rw [← hr2]
    have hmul : r ^ 2 * (-1 + s * (1 / r)) + (r ^ 2 + 6) = r * s + 6 := by field_simp [hr_pos.ne']; ring
    rw [hmul]; positivity
  have hD3_neg : quarticD3 N x < 0 := by
    unfold quarticD3
    have hx3 : x ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ hx_neg
    have h4 : 0 < 4 * N ^ 2 := by positivity
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h4 hx3) hlin_pos
  have hD4_nn : 0 ≤ quarticD4 N x := by unfold quarticD4; positivity
  have hV3_bd : -(K3 * (N * V2)) / (N * r) ≤ V3 := (div_le_iff₀ (mul_pos hN hr_pos)).mpr (by linarith)
  have hV4_bd : V4 ≤ ((N * V2) ^ 2 + psiN * (N * V2)) / N ^ 2 := (le_div_iff₀ (sq_pos_of_pos hN)).mpr (by linarith)
  have hstep : quarticD0 N x + V2 * quarticD2 N x + V3 * quarticD3 N x + V4 * quarticD4 N x ≤
      quarticD0 N x + V2 * quarticD2 N x + (-(K3 * (N * V2)) / (N * r)) * quarticD3 N x +
        (((N * V2) ^ 2 + psiN * (N * V2)) / N ^ 2) * quarticD4 N x := by
    have h3 : V3 * quarticD3 N x ≤ (-(K3 * (N * V2)) / (N * r)) * quarticD3 N x :=
      mul_le_mul_of_nonpos_right hV3_bd hD3_neg.le
    have h4 := mul_le_mul_of_nonneg_right hV4_bd hD4_nn
    linarith
  refine (div_le_div_of_nonneg_right hstep hN.le).trans_eq ?_
  unfold quarticD0 quarticD2 quarticD3 quarticD4 quarticOuterPoly
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [x, t]
  rw [← hr2]
  field_simp [hr_pos.ne']; ring

/-- Convexity of `B ↦ quarticOuterPoly B psiN K3 s isLeft t`: negative at BOTH `B = 0` and
    `B = B_hi` implies negative for ALL `B ∈ [0, B_hi]`! -/
theorem quarticOuterPoly_lt_zero_of_endpoints {B B_hi psiN K3 s t : ℝ} {isLeft : Bool}
    (hB0 : 0 ≤ B) (hBhi : B ≤ B_hi) (hBhi_pos : 0 < B_hi)
    (h0 : quarticOuterPoly 0 psiN K3 s isLeft t < 0)
    (h1 : quarticOuterPoly B_hi psiN K3 s isLeft t < 0) :
    quarticOuterPoly B psiN K3 s isLeft t < 0 := by
  have hconv : quarticOuterPoly B psiN K3 s isLeft t * B_hi =
      (B_hi - B) * quarticOuterPoly 0 psiN K3 s isLeft t +
      B * quarticOuterPoly B_hi psiN K3 s isLeft t -
      B * (B_hi - B) * B_hi * (1 - s * t) ^ 4 := by
    unfold quarticOuterPoly; cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hnn : 0 ≤ B * (B_hi - B) * B_hi * (1 - s * t) ^ 4 := by
    have : 0 ≤ B_hi - B := by linarith
    have : 0 ≤ (1 - s * t) ^ 4 := by positivity
    positivity
  have hcomb : (B_hi - B) * quarticOuterPoly 0 psiN K3 s isLeft t +
      B * quarticOuterPoly B_hi psiN K3 s isLeft t < 0 := by
    rcases eq_or_lt_of_le hB0 with rfl | hBpos
    · nlinarith
    · have hterm1 : (B_hi - B) * quarticOuterPoly 0 psiN K3 s isLeft t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le
      have hterm2 : B * quarticOuterPoly B_hi psiN K3 s isLeft t < 0 :=
        mul_neg_of_pos_of_neg hBpos h1
      linarith
  nlinarith

/-- **`GRH17b.2` MASTER LINEAR-3-POINT QUARTIC HYPERBOLICITY THEOREM:**
    Reduces `IsHyperbolicRealPoly (jensenPoly γ 4 n)` directly to four `quarticOuterPoly < 0`
    endpoint inequalities at `B = 0` and `B = B_hi` (ZERO depressed-quartic algebra, ZERO
    Cramér–Rao lower bound on `V_2`, ZERO `a_4` denominators!). -/
theorem jensenPoly_deg4_hyperbolic_of_moment_bounds {γ M : ℕ → ℝ} {n : ℕ}
    {V2 V3 V4 B_hi psiN spsi K3_left s1 s3 : ℝ}
    (hγ : ∀ k : ℕ, k ≤ 4 → γ (n + k) = ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) * M (n + k))
    (hMn : 0 < M n) (hMn1 : 0 < M (n + 1)) (hMn4 : 0 < M (n + 4))
    (hV2_eq : V2 = M (n + 2) / (M n * (M (n + 1) / M n) ^ 2) - 1)
    (hV3_eq : V3 = M (n + 3) / (M n * (M (n + 1) / M n) ^ 3) - 3 * V2 - 1)
    (hV4_eq : V4 = M (n + 4) / (M n * (M (n + 1) / M n) ^ 4) - 4 * V3 - 6 * V2 - 1)
    (hBhi_pos : 0 < B_hi) (hspsi_nn : 0 ≤ spsi) (hspsi_sq : psiN ≤ spsi ^ 2)
    (hs1_neg : s1 < 0) (hs3_pos : 0 < s3)
    (hs1_gt6 : 6 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ) < -s1)
    (hs3_lt_r : s3 < Real.sqrt ((2 * n + 1 : ℕ) : ℝ))
    (hBhi_mid : B_hi * (((2 * n + 1 : ℕ) : ℝ) + 6) ^ 2 < ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) + 2))
    (hV2_nn : 0 ≤ V2)
    (hV2_ub : ((2 * n + 1 : ℕ) : ℝ) * V2 ≤ B_hi)
    (hV4_ge : V2 ^ 2 ≤ V4)
    (hV4_ub : ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (V4 - V2 ^ 2) ≤ psiN * (((2 * n + 1 : ℕ) : ℝ) * V2))
    (hV3_cs : V3 ^ 2 ≤ V2 * (V4 - V2 ^ 2))
    (hV3_left : ((2 * n + 1 : ℕ) : ℝ) * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) * V3 ≤ K3_left * (((2 * n + 1 : ℕ) : ℝ) * V2))
    (hp1_0 : quarticOuterPoly 0 psiN K3_left s1 true (1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) < 0)
    (hp1_hi : quarticOuterPoly B_hi psiN K3_left s1 true (1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) < 0)
    (hp3_0 : quarticOuterPoly 0 psiN spsi s3 false (1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) < 0)
    (hp3_hi : quarticOuterPoly B_hi psiN spsi s3 false (1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) < 0) :
    IsHyperbolicRealPoly (jensenPoly γ 4 n) := by
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set y : ℝ := M (n + 1) / M n
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hr_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hr2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
  have hfac_pos : ∀ k : ℕ, (0 : ℝ) < (Nat.factorial k : ℝ) := fun k => Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hγn_pos : 0 < γ n := by
    have h0 := hγ 0 (by norm_num); rw [Nat.add_zero] at h0; rw [h0]
    exact mul_pos (div_pos (hfac_pos n) (hfac_pos (2 * n))) hMn
  have hγ4_pos : 0 < γ (n + 4) := by
    rw [hγ 4 le_rfl]; exact mul_pos (div_pos (hfac_pos (n + 4)) (hfac_pos (2 * (n + 4)))) hMn4
  have hdeg := (jensenPoly_ne_zero_and_natDegree (γ := γ) (d := 4) (n := n) hγ4_pos.ne').2
  have hlead : 0 < (jensenPoly γ 4 n).coeff 4 := by
    unfold jensenPoly
    change 0 < Polynomial.lcoeff ℝ 4 (∑ j ∈ Finset.range 5,
      Polynomial.C ((Nat.choose 4 j : ℝ) * γ (n + j)) * (Polynomial.X : Polynomial ℝ) ^ j)
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 4]
    · simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]; exact hγ4_pos
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by norm_num)) h
  set S : ℝ := (N + 2) * (N + 4) * (N + 6) / γ n
  have hS_pos : 0 < S := div_pos (by positivity) hγn_pos
  have hscale_pos : 0 < 2 * N / y := div_pos (by positivity) hy_pos
  set t : ℝ := 1 / Real.sqrt N
  set x1 : ℝ := -1 + s1 * t
  set x2 : ℝ := -(N + 6) / N
  set x3 : ℝ := -1 + s3 * t
  have hx12 : x1 < x2 := by
    dsimp only [x1, x2, t]
    have h6 : 6 / N < -s1 / Real.sqrt N := by
      have h2 := div_lt_div_of_pos_right hs1_gt6 hr_pos
      rw [div_div, Real.mul_self_sqrt hN_pos.le] at h2; exact h2
    rw [neg_div] at h6
    have hx2_eq : -(N + 6) / N = -1 - 6 / N := by field_simp [hN_pos.ne']; ring
    rw [hx2_eq, mul_one_div]; linarith
  have hx23 : x2 < x3 := by
    dsimp only [x2, x3, t]
    have hx2_eq : -(N + 6) / N = -1 - 6 / N := by field_simp [hN_pos.ne']; ring
    rw [hx2_eq]
    have h1 : 0 < 6 / N := by positivity
    have h2 : 0 < s3 * (1 / Real.sqrt N) := by positivity
    linarith
  have hV4_le : N ^ 2 * V4 ≤ (N * V2) ^ 2 + psiN * (N * V2) := by
    have : N ^ 2 * (V4 - V2 ^ 2) ≤ psiN * (N * V2) := hV4_ub
    nlinarith
  have hV3_ge : -(spsi * (N * V2)) ≤ N * Real.sqrt N * V3 := by
    have hsq : (N * Real.sqrt N * V3) ^ 2 ≤ (spsi * (N * V2)) ^ 2 := by
      have hL : (N * Real.sqrt N * V3) ^ 2 = N * (N ^ 2 * V3 ^ 2) := by
        calc (N * Real.sqrt N * V3) ^ 2 = N ^ 2 * Real.sqrt N ^ 2 * V3 ^ 2 := by ring
          _ = N ^ 2 * N * V3 ^ 2 := by rw [hr2]
          _ = N * (N ^ 2 * V3 ^ 2) := by ring
      have h1 : N ^ 2 * V3 ^ 2 ≤ V2 * (N ^ 2 * (V4 - V2 ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hV3_cs (sq_nonneg N); linarith
      have h2 : V2 * (N ^ 2 * (V4 - V2 ^ 2)) ≤ V2 * (psiN * (N * V2)) :=
        mul_le_mul_of_nonneg_left hV4_ub hV2_nn
      have h3 : N * (V2 * (psiN * (N * V2))) = psiN * (N * V2) ^ 2 := by ring
      have h4 : psiN * (N * V2) ^ 2 ≤ spsi ^ 2 * (N * V2) ^ 2 :=
        mul_le_mul_of_nonneg_right hspsi_sq (sq_nonneg _)
      rw [hL, mul_pow]
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) hN_pos.le).trans (by rw [h3]; exact h4)
    have hnn : 0 ≤ spsi * (N * V2) := mul_nonneg hspsi_nn (mul_nonneg hN_pos.le hV2_nn)
    nlinarith
  have hdecomp_all : ∀ x : ℝ, S * Polynomial.eval (2 * N / y * x) (jensenPoly γ 4 n) =
      quarticD0 N x + V2 * quarticD2 N x + V3 * quarticD3 N x + V4 * quarticD4 N x := fun x => by
    have h := jensenPoly_deg4_eval_linear_decomp hγ hMn hMn1 x
    dsimp only at h
    rw [← hV2_eq, ← hV3_eq, ← hV4_eq] at h
    exact h
  have hval1 : Polynomial.eval (2 * N / y * x1) (jensenPoly γ 4 n) < 0 := by
    have hle := quartic_outer_left_le hN_pos hs1_neg hs1_gt6 hV4_le hV3_left
    dsimp only at hle
    have hpoly_neg : quarticOuterPoly (N * V2) psiN K3_left s1 true t < 0 :=
      quarticOuterPoly_lt_zero_of_endpoints (mul_nonneg hN_pos.le hV2_nn) hV2_ub hBhi_pos hp1_0 hp1_hi
    have hneg_div : (S * Polynomial.eval (2 * N / y * x1) (jensenPoly γ 4 n)) / N < 0 := by
      rw [hdecomp_all x1]; exact lt_of_le_of_lt hle hpoly_neg
    have hneg_S : S * Polynomial.eval (2 * N / y * x1) (jensenPoly γ 4 n) < 0 := by
      by_contra hge; push Not at hge; linarith [div_nonneg hge hN_pos.le]
    by_contra hge; push Not at hge; linarith [mul_nonneg hS_pos.le hge]
  have hval2 : 0 < Polynomial.eval (2 * N / y * x2) (jensenPoly γ 4 n) := by
    have hdecomp := hdecomp_all x2
    rw [quartic_eval_mid_point N V2 V3 V4 hN_pos.ne'] at hdecomp
    have hV4_nn : 0 ≤ V4 := (sq_nonneg V2).trans hV4_ge
    have hnum_pos : 0 < 12 * (N + 2) - 12 * (N + 6) ^ 2 * V2 + (N + 6) ^ 3 * V4 := by
      have hterm : (N * V2) * (N + 6) ^ 2 ≤ B_hi * (N + 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hV2_ub (sq_nonneg _)
      have hmid : B_hi * (N + 6) ^ 2 < N * (N + 2) := hBhi_mid
      have hlt_raw : (N * V2) * (N + 6) ^ 2 < N * (N + 2) := lt_of_le_of_lt hterm hmid
      have hlt : N * ((N + 6) ^ 2 * V2) < N * (N + 2) := by
        have heq : N * ((N + 6) ^ 2 * V2) = (N * V2) * (N + 6) ^ 2 := by ring
        rw [heq]; exact hlt_raw
      have h12 : (N + 6) ^ 2 * V2 < N + 2 := lt_of_mul_lt_mul_left hlt hN_pos.le
      have h4 : 0 ≤ (N + 6) ^ 3 * V4 := by positivity
      linarith
    have hpos_S : 0 < S * Polynomial.eval (2 * N / y * x2) (jensenPoly γ 4 n) := by
      rw [hdecomp]; exact div_pos (mul_pos hnum_pos (by linarith)) hN_pos
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hS_pos.le hle]
  have hval3 : Polynomial.eval (2 * N / y * x3) (jensenPoly γ 4 n) < 0 := by
    have hle := quartic_outer_right_le hN_pos hs3_pos hs3_lt_r hV4_le hV3_ge
    dsimp only at hle
    have hpoly_neg : quarticOuterPoly (N * V2) psiN spsi s3 false t < 0 :=
      quarticOuterPoly_lt_zero_of_endpoints (mul_nonneg hN_pos.le hV2_nn) hV2_ub hBhi_pos hp3_0 hp3_hi
    have hneg_div : (S * Polynomial.eval (2 * N / y * x3) (jensenPoly γ 4 n)) / N < 0 := by
      rw [hdecomp_all x3]; exact lt_of_le_of_lt hle hpoly_neg
    have hneg_S : S * Polynomial.eval (2 * N / y * x3) (jensenPoly γ 4 n) < 0 := by
      by_contra hge; push Not at hge; linarith [div_nonneg hge hN_pos.le]
    by_contra hge; push Not at hge; linarith [mul_nonneg hS_pos.le hge]
  exact isHyperbolicRealPoly_quartic_of_three_points hdeg hlead
    (mul_lt_mul_of_pos_left hx12 hscale_pos) (mul_lt_mul_of_pos_left hx23 hscale_pos)
    hval1 hval2 hval3

/-- Elementary interval upper bound for any degree-4 polynomial `c0 + c1 t + c2 t^2 + c3 t^3 + c4 t^4`
    on `0 ≤ t_lo ≤ t ≤ t_hi`. -/
theorem poly4_lt_zero_of_interval {c0 c1 c2 c3 c4 t_lo t_hi t : ℝ}
    (ht_nn : 0 ≤ t_lo) (hlo : t_lo ≤ t) (hhi : t ≤ t_hi)
    (hsum : c0 + (if 0 ≤ c1 then c1 * t_hi else c1 * t_lo) +
      (if 0 ≤ c2 then c2 * t_hi ^ 2 else c2 * t_lo ^ 2) +
      (if 0 ≤ c3 then c3 * t_hi ^ 3 else c3 * t_lo ^ 3) +
      (if 0 ≤ c4 then c4 * t_hi ^ 4 else c4 * t_lo ^ 4) < 0) :
    c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 < 0 := by
  have ht0 : 0 ≤ t := ht_nn.trans hlo
  have h1 : c1 * t ≤ if 0 ≤ c1 then c1 * t_hi else c1 * t_lo := by
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left hhi hc
    · exact mul_le_mul_of_nonpos_left hlo (le_of_not_ge hc)
  have h2 : c2 * t ^ 2 ≤ if 0 ≤ c2 then c2 * t_hi ^ 2 else c2 * t_lo ^ 2 := by
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 hhi 2) hc
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ht_nn hlo 2) (le_of_not_ge hc)
  have h3 : c3 * t ^ 3 ≤ if 0 ≤ c3 then c3 * t_hi ^ 3 else c3 * t_lo ^ 3 := by
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 hhi 3) hc
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ht_nn hlo 3) (le_of_not_ge hc)
  have h4 : c4 * t ^ 4 ≤ if 0 ≤ c4 then c4 * t_hi ^ 4 else c4 * t_lo ^ 4 := by
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 hhi 4) hc
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ht_nn hlo 4) (le_of_not_ge hc)
  linarith

/-- Elementary tail upper bound for `c0 + c1 t + c2 t^2 + c3 t^3 + c4 t^4 < 0` on `0 ≤ t ≤ t0`
    by factoring `t` out of the higher-order terms. -/
theorem poly4_lt_zero_of_tail {c0 c1 c2 c3 c4 t0 t : ℝ}
    (ht0 : 0 ≤ t) (ht_le : t ≤ t0)
    (hsum : c0 + t0 * max 0 (c1 + max 0 (c2 * t0) + max 0 (c3 * t0 ^ 2) + max 0 (c4 * t0 ^ 3)) < 0) :
    c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 < 0 := by
  have ht0_nn : 0 ≤ t0 := ht0.trans ht_le
  have h2 : c2 * t ≤ max 0 (c2 * t0) := by
    rcases le_total 0 c2 with hc | hc
    · exact (mul_le_mul_of_nonneg_left ht_le hc).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hc ht0).trans (le_max_left _ _)
  have h3 : c3 * t ^ 2 ≤ max 0 (c3 * t0 ^ 2) := by
    rcases le_total 0 c3 with hc | hc
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht_le 2) hc).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg t)).trans (le_max_left _ _)
  have h4 : c4 * t ^ 3 ≤ max 0 (c4 * t0 ^ 3) := by
    rcases le_total 0 c4 with hc | hc
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht_le 3) hc).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg ht0 3)).trans (le_max_left _ _)
  have hinner : c1 + c2 * t + c3 * t ^ 2 + c4 * t ^ 3 ≤
      max 0 (c1 + max 0 (c2 * t0) + max 0 (c3 * t0 ^ 2) + max 0 (c4 * t0 ^ 3)) :=
    (by linarith : c1 + c2 * t + c3 * t ^ 2 + c4 * t ^ 3 ≤
      c1 + max 0 (c2 * t0) + max 0 (c3 * t0 ^ 2) + max 0 (c4 * t0 ^ 3)).trans (le_max_right _ _)
  have hmul : t * (c1 + c2 * t + c3 * t ^ 2 + c4 * t ^ 3) ≤
      t0 * max 0 (c1 + max 0 (c2 * t0) + max 0 (c3 * t0 ^ 2) + max 0 (c4 * t0 ^ 3)) :=
    (mul_le_mul_of_nonneg_left hinner ht0).trans (mul_le_mul_of_nonneg_right ht_le (le_max_left _ _))
  have hrew : c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 =
      c0 + t * (c1 + c2 * t + c3 * t ^ 2 + c4 * t ^ 3) := by ring
  linarith

end

#print axioms isHyperbolicRealPoly_quartic_of_three_points
#print axioms jensenPoly_deg4_eval_linear_decomp
#print axioms jensenPoly_deg4_hyperbolic_of_moment_bounds
#print axioms poly4_lt_zero_of_interval
#print axioms poly4_lt_zero_of_tail

end ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
