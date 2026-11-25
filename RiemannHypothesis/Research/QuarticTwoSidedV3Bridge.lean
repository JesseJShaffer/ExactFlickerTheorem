module

public import RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
public import RiemannHypothesis.Research.BrascampLiebFourthMomentEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge

open MeasureTheory Filter Set Topology Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebFourthMomentEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: UNIVERSAL 3-LINE TELESCOPING LOWER BOUND `V_3(n) ≥ V_2(n) - V_2(n - 1)`
-- ============================================================================

/-- **Universal Telescoping Skewness Lower Bound (`V_3(n) ≥ V_2(n) - V_2(n - 1)`):**
    For ANY strictly positive kernel `Φ` on `(0, ∞)` and any `n ≥ 1` whose moments
    `M_{n-1}, M_n, M_{n+1}, M_{n+2}, M_{n+3}` exist with `M_{n-1}, M_n, M_{n+1} > 0`,
    integrating `4/y - 6 u^2/y^2 + 4 u^4/y^3 - u^6/y^4 = 1/u^2 - (u^2 - y)^4 / (y^4 u^2) ≤ 1/u^2`
    against `u^{2n} Φ(u)` yields `V_2(n) - V_2(n - 1) ≤ V_3(n)` unconditionally. -/
theorem V3_ge_V2_sub_V2_prev {Φ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hΦ_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u)
    (hint_prev : IntegrableOn (fun u => u ^ (2 * (n - 1)) * Φ u) (Set.Ioi 0))
    (hint0 : IntegrableOn (fun u => u ^ (2 * n) * Φ u) (Set.Ioi 0))
    (hint1 : IntegrableOn (fun u => u ^ (2 * (n + 1)) * Φ u) (Set.Ioi 0))
    (hint2 : IntegrableOn (fun u => u ^ (2 * (n + 2)) * Φ u) (Set.Ioi 0))
    (hint3 : IntegrableOn (fun u => u ^ (2 * (n + 3)) * Φ u) (Set.Ioi 0))
    (_hMn_prev : 0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * Φ u)
    (hMn : 0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u)
    (hMn1 : 0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * Φ u) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    let V2_prev : ℝ := M (n - 1) * M (n + 1) / M n ^ 2 - 1
    V2 - V2_prev ≤ V3 := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
  set y : ℝ := M (n + 1) / M n
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V2_prev : ℝ := M (n - 1) * M (n + 1) / M n ^ 2 - 1
  have hy_pos : 0 < y := div_pos hMn1 hMn
  let g : ℝ → ℝ := fun u =>
    (((4 / y) * (u ^ (2 * n) * Φ u) - (6 / y ^ 2) * (u ^ (2 * (n + 1)) * Φ u)) +
      (4 / y ^ 3) * (u ^ (2 * (n + 2)) * Φ u)) - (1 / y ^ 4) * (u ^ (2 * (n + 3)) * Φ u)
  have hg1 : IntegrableOn (fun u => (4 / y) * (u ^ (2 * n) * Φ u) -
      (6 / y ^ 2) * (u ^ (2 * (n + 1)) * Φ u)) (Set.Ioi 0) :=
    (hint0.const_mul (4 / y)).sub (hint1.const_mul (6 / y ^ 2))
  have hg2 : IntegrableOn (fun u => ((4 / y) * (u ^ (2 * n) * Φ u) -
      (6 / y ^ 2) * (u ^ (2 * (n + 1)) * Φ u)) +
      (4 / y ^ 3) * (u ^ (2 * (n + 2)) * Φ u)) (Set.Ioi 0) :=
    hg1.add (hint2.const_mul (4 / y ^ 3))
  have hg_int : IntegrableOn g (Set.Ioi 0) := hg2.sub (hint3.const_mul (1 / y ^ 4))
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ), g u ≤ u ^ (2 * (n - 1)) * Φ u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hΦu : 0 < Φ u := hΦ_pos u hu
    have hpow0 : u ^ (2 * n) = u ^ 2 * u ^ (2 * (n - 1)) := by
      rw [← pow_add, show 2 + 2 * (n - 1) = 2 * n by
        have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        linarith]
    have hpow1 : u ^ (2 * (n + 1)) = u ^ 4 * u ^ (2 * (n - 1)) := by
      rw [← pow_add, show 4 + 2 * (n - 1) = 2 * (n + 1) by
        have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        linarith]
    have hpow2 : u ^ (2 * (n + 2)) = u ^ 6 * u ^ (2 * (n - 1)) := by
      rw [← pow_add, show 6 + 2 * (n - 1) = 2 * (n + 2) by
        have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        linarith]
    have hpow3 : u ^ (2 * (n + 3)) = u ^ 8 * u ^ (2 * (n - 1)) := by
      rw [← pow_add, show 8 + 2 * (n - 1) = 2 * (n + 3) by
        have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        linarith]
    have hdiff : u ^ (2 * (n - 1)) * Φ u - g u =
        ((u ^ 2 - y) ^ 4 / y ^ 4) * (u ^ (2 * (n - 1)) * Φ u) := by
      dsimp only [g]; rw [hpow0, hpow1, hpow2, hpow3]
      field_simp [hy_pos.ne']; ring
    have hnn : 0 ≤ ((u ^ 2 - y) ^ 4 / y ^ 4) * (u ^ (2 * (n - 1)) * Φ u) := by positivity
    linarith
  have hint_le : (∫ u in Set.Ioi (0 : ℝ), g u) ≤ M (n - 1) :=
    setIntegral_mono_on hg_int hint_prev measurableSet_Ioi hpt
  have hg_eval : (∫ u in Set.Ioi (0 : ℝ), g u) =
      (4 / y) * M n - (6 / y ^ 2) * M (n + 1) + (4 / y ^ 3) * M (n + 2) - (1 / y ^ 4) * M (n + 3) := by
    dsimp only [g]
    rw [integral_sub hg2 (hint3.const_mul (1 / y ^ 4)),
      integral_add hg1 (hint2.const_mul (4 / y ^ 3)),
      integral_sub (hint0.const_mul (4 / y)) (hint1.const_mul (6 / y ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hg_eval] at hint_le
  have hMn_ne : M n ≠ 0 := hMn.ne'
  have hMn1_ne : M (n + 1) ≠ 0 := hMn1.ne'
  have hM1 : M (n + 1) = M n * y := by dsimp only [y]; field_simp [hMn_ne]
  have hM2 : M (n + 2) = M n * y ^ 2 * (1 + V2) := by dsimp only [V2]; field_simp [hMn_ne, hy_pos.ne']; ring
  have hM3 : M (n + 3) = M n * y ^ 3 * (1 + 3 * V2 + V3) := by dsimp only [V3]; field_simp [hMn_ne, hy_pos.ne']; ring
  have hMprev : M (n - 1) = (M n / y) * (1 + V2_prev) := by
    dsimp only [V2_prev, y]; field_simp [hMn_ne, hMn1_ne]; ring
  have hLHS : (4 / y) * M n - (6 / y ^ 2) * M (n + 1) + (4 / y ^ 3) * M (n + 2) - (1 / y ^ 4) * M (n + 3) =
      (M n / y) * (1 + V2 - V3) := by
    rw [hM1, hM2, hM3]; field_simp [hy_pos.ne']; ring
  rw [hLHS, hMprev] at hint_le
  have hfac : 0 < M n / y := div_pos hMn hy_pos
  have h1 := le_of_mul_le_mul_left hint_le hfac
  linarith

-- ============================================================================
-- SECTION 2: TWO-SIDED-`V_3` LINEAR 3-POINT QUARTIC HYPERBOLICITY BRIDGE
-- ============================================================================

private theorem quartic_outer_left_le' {N V2 V3 V4 psiN K3 s : ℝ}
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
    dsimp only [x, t]; have : s * (1 / r) < 0 := mul_neg_of_neg_of_pos hs_neg (by positivity); linarith
  have hlin_neg : N * x + (N + 6) < 0 := by
    dsimp only [x, t]; rw [← hr2]
    have hmul : r ^ 2 * (-1 + s * (1 / r)) + (r ^ 2 + 6) = r * s + 6 := by field_simp [hr_pos.ne']; ring
    rw [hmul]; have : 6 < -s * r := (div_lt_iff₀ hr_pos).mp hs_gt6; linarith
  have hD3_pos : 0 < quarticD3 N x := by
    unfold quarticD3
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (Odd.pow_neg ⟨1, rfl⟩ hx_neg)) hlin_neg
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
  simp only [↓reduceIte]; dsimp only [x, t]; rw [← hr2]; field_simp [hr_pos.ne']; ring

private theorem quartic_outer_right_le' {N V2 V3 V4 psiN K3 s : ℝ}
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
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (Odd.pow_neg ⟨1, rfl⟩ hx_neg)) hlin_pos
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
  simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [x, t]; rw [← hr2]; field_simp [hr_pos.ne']; ring

/-- **Two-Sided-`V_3` Linear 3-Point Quartic Hyperbolicity Bridge:**
    Same exact linear-in-`(V2, V3, V4)` 3-point certificate as `jensenPoly_deg4_hyperbolic_of_moment_bounds`,
    but accepts an independent sharper right-hand skewness floor `-(K3_right * (N * V2)) ≤ N √N V3`
    (e.g., from `V3_ge_V2_sub_V2_prev`) in addition to `N √N V3 ≤ K3_left * (N * V2)`. -/
theorem jensenPoly_deg4_hyperbolic_of_two_sided_V3 {γ M : ℕ → ℝ} {n : ℕ}
    {V2 V3 V4 B_hi psiN K3_left K3_right s1 s3 : ℝ}
    (hγ : ∀ k : ℕ, k ≤ 4 → γ (n + k) = ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) * M (n + k))
    (hMn : 0 < M n) (hMn1 : 0 < M (n + 1)) (hMn4 : 0 < M (n + 4))
    (hV2_eq : V2 = M (n + 2) / (M n * (M (n + 1) / M n) ^ 2) - 1)
    (hV3_eq : V3 = M (n + 3) / (M n * (M (n + 1) / M n) ^ 3) - 3 * V2 - 1)
    (hV4_eq : V4 = M (n + 4) / (M n * (M (n + 1) / M n) ^ 4) - 4 * V3 - 6 * V2 - 1)
    (hBhi_pos : 0 < B_hi) (hs1_neg : s1 < 0) (hs3_pos : 0 < s3)
    (hs1_gt6 : 6 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ) < -s1)
    (hs3_lt_r : s3 < Real.sqrt ((2 * n + 1 : ℕ) : ℝ))
    (hBhi_mid : B_hi * (((2 * n + 1 : ℕ) : ℝ) + 6) ^ 2 < ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) + 2))
    (hV2_nn : 0 ≤ V2)
    (hV2_ub : ((2 * n + 1 : ℕ) : ℝ) * V2 ≤ B_hi)
    (hV4_ge : V2 ^ 2 ≤ V4)
    (hV4_ub : ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (V4 - V2 ^ 2) ≤ psiN * (((2 * n + 1 : ℕ) : ℝ) * V2))
    (hV3_left : ((2 * n + 1 : ℕ) : ℝ) * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) * V3 ≤ K3_left * (((2 * n + 1 : ℕ) : ℝ) * V2))
    (hV3_right : -(K3_right * (((2 * n + 1 : ℕ) : ℝ) * V2)) ≤ ((2 * n + 1 : ℕ) : ℝ) * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) * V3)
    (hp1_0 : quarticOuterPoly 0 psiN K3_left s1 true (1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) < 0)
    (hp1_hi : quarticOuterPoly B_hi psiN K3_left s1 true (1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) < 0)
    (hp3_0 : quarticOuterPoly 0 psiN K3_right s3 false (1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) < 0)
    (hp3_hi : quarticOuterPoly B_hi psiN K3_right s3 false (1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) < 0) :
    IsHyperbolicRealPoly (jensenPoly γ 4 n) := by
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set y : ℝ := M (n + 1) / M n
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hr_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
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
  have hdecomp_all : ∀ x : ℝ, S * Polynomial.eval (2 * N / y * x) (jensenPoly γ 4 n) =
      quarticD0 N x + V2 * quarticD2 N x + V3 * quarticD3 N x + V4 * quarticD4 N x := fun x => by
    have h := jensenPoly_deg4_eval_linear_decomp hγ hMn hMn1 x
    dsimp only at h; rw [← hV2_eq, ← hV3_eq, ← hV4_eq] at h; exact h
  have hval1 : Polynomial.eval (2 * N / y * x1) (jensenPoly γ 4 n) < 0 := by
    have hle := quartic_outer_left_le' hN_pos hs1_neg hs1_gt6 hV4_le hV3_left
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
      have hlt : N * ((N + 6) ^ 2 * V2) < N * (N + 2) := by
        have heq : N * ((N + 6) ^ 2 * V2) = (N * V2) * (N + 6) ^ 2 := by ring
        rw [heq]; exact lt_of_le_of_lt hterm hBhi_mid
      have h12 : (N + 6) ^ 2 * V2 < N + 2 := lt_of_mul_lt_mul_left hlt hN_pos.le
      have h4 : 0 ≤ (N + 6) ^ 3 * V4 := by positivity
      linarith
    have hpos_S : 0 < S * Polynomial.eval (2 * N / y * x2) (jensenPoly γ 4 n) := by
      rw [hdecomp]; exact div_pos (mul_pos hnum_pos (by linarith)) hN_pos
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hS_pos.le hle]
  have hval3 : Polynomial.eval (2 * N / y * x3) (jensenPoly γ 4 n) < 0 := by
    have hle := quartic_outer_right_le' hN_pos hs3_pos hs3_lt_r hV4_le hV3_right
    dsimp only at hle
    have hpoly_neg : quarticOuterPoly (N * V2) psiN K3_right s3 false t < 0 :=
      quarticOuterPoly_lt_zero_of_endpoints (mul_nonneg hN_pos.le hV2_nn) hV2_ub hBhi_pos hp3_0 hp3_hi
    have hneg_div : (S * Polynomial.eval (2 * N / y * x3) (jensenPoly γ 4 n)) / N < 0 := by
      rw [hdecomp_all x3]; exact lt_of_le_of_lt hle hpoly_neg
    have hneg_S : S * Polynomial.eval (2 * N / y * x3) (jensenPoly γ 4 n) < 0 := by
      by_contra hge; push Not at hge; linarith [div_nonneg hge hN_pos.le]
    by_contra hge; push Not at hge; linarith [mul_nonneg hS_pos.le hge]
  exact isHyperbolicRealPoly_quartic_of_three_points hdeg hlead
    (mul_lt_mul_of_pos_left hx12 hscale_pos) (mul_lt_mul_of_pos_left hx23 hscale_pos)
    hval1 hval2 hval3

-- ============================================================================
-- SECTION 3: GENERALIZED `h_n` INFIMUM, `div8` BRACKETS & CURVATURE HELPERS
-- ============================================================================

/-- **Generalized `u_*`-Root Infimum Bound on `2n / u^4 + α e^{2u} / u^2` (`α > 0`):**
    For ANY `α > 0`, `n ≥ 1`, and `u0 > 1` satisfying `4n ≤ α u0^2 (u0 - 1) e^{2 u0}`,
    `(2n / u0^4) ((u0 + 1) / (u0 - 1)) ≤ 2n / u^4 + α e^{2u} / u^2` for ALL `u > 0`. -/
theorem h_n_ge_of_u0_gen {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) {u0 : ℝ} (hu0 : 1 < u0)
    (hphi : 4 * (n : ℝ) ≤ α * u0 ^ 2 * (u0 - 1) * Real.exp (2 * u0)) :
    ∀ u : ℝ, 0 < u →
      (2 * (n : ℝ) / u0 ^ 4) * ((u0 + 1) / (u0 - 1)) ≤
        2 * (n : ℝ) / u ^ 4 + α * Real.exp (2 * u) / u ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
  let φ : ℝ → ℝ := fun t => α * t ^ 2 * (t - 1) * Real.exp (2 * t)
  have hφ_cont : ContinuousOn φ (Set.Icc (1 : ℝ) u0) :=
    (((continuous_const.mul (continuous_pow 2)).mul (continuous_id.sub continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hφ1 : φ 1 = 0 := by dsimp only [φ]; ring
  have hmem : (4 * (n : ℝ)) ∈ Set.Icc (φ 1) (φ u0) := ⟨by rw [hφ1]; positivity, hphi⟩
  obtain ⟨us, hus_mem, hφ_us⟩ := intermediate_value_Icc hu0.le hφ_cont hmem
  have hus_gt1 : 1 < us := by
    rcases eq_or_lt_of_le hus_mem.1 with rfl | hlt
    · rw [hφ1] at hφ_us; linarith
    · exact hlt
  have hus_pos : 0 < us := by linarith
  have hφ_mono : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → φ a ≤ φ b := fun {a b} ha hab => by
    dsimp only [φ]
    have h1 : α * a ^ 2 ≤ α * b ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hab 2) hα.le
    have h2 : α * a ^ 2 * (a - 1) ≤ α * b ^ 2 * (b - 1) :=
      mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    have hb1 : 0 ≤ b - 1 := by linarith
    exact mul_le_mul h2 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  let hn_fn : ℝ → ℝ := fun t => 2 * (n : ℝ) / t ^ 4 + α * Real.exp (2 * t) / t ^ 2
  have hfn_d : ∀ t : ℝ, 0 < t → HasDerivAt hn_fn (2 / t ^ 5 * (φ t - 4 * (n : ℝ))) t := fun t ht => by
    have h1 : HasDerivAt (fun x : ℝ => 2 * (n : ℝ) / x ^ 4) (-(8 * (n : ℝ)) / t ^ 5) t := by
      refine ((hasDerivAt_const t (2 * (n : ℝ))).div (hasDerivAt_pow 4 t) (pow_pos ht 4).ne').congr_deriv ?_
      field_simp [ht.ne']; ring
    have h2 : HasDerivAt (fun x : ℝ => α * Real.exp (2 * x) / x ^ 2)
        ((2 * α * (t - 1) * Real.exp (2 * t)) / t ^ 3) t := by
      have he : HasDerivAt (fun x : ℝ => α * Real.exp (2 * x)) ((2 * α) * Real.exp (2 * t)) t := by
        refine ((((hasDerivAt_id t).const_mul 2).exp).const_mul α).congr_deriv ?_; simp only [id_eq]; ring
      refine (he.div (hasDerivAt_pow 2 t) (sq_pos_of_pos ht).ne').congr_deriv ?_
      field_simp [ht.ne']; ring
    refine (h1.add h2).congr_deriv ?_
    dsimp only [φ]; field_simp [ht.ne']; ring
  have hval_us : hn_fn us = (2 * (n : ℝ) / us ^ 4) * ((us + 1) / (us - 1)) := by
    have he_eq : α * Real.exp (2 * us) = 4 * (n : ℝ) / (us ^ 2 * (us - 1)) := by
      rw [eq_div_iff (mul_pos (sq_pos_of_pos hus_pos) (by linarith)).ne']
      dsimp only [φ] at hφ_us; linarith
    dsimp only [hn_fn]; rw [he_eq]
    field_simp [hus_pos.ne', (show (0 : ℝ) < us - 1 by linarith).ne']; ring
  have hu0_le : (2 * (n : ℝ) / u0 ^ 4) * ((u0 + 1) / (u0 - 1)) ≤ hn_fn us := by
    rw [hval_us]
    have h1 : 2 * (n : ℝ) / u0 ^ 4 ≤ 2 * (n : ℝ) / us ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hus_pos 4) (pow_le_pow_left₀ hus_pos.le hus_mem.2 4)
    have h2 : (u0 + 1) / (u0 - 1) ≤ (us + 1) / (us - 1) := by
      have he1 : (u0 + 1) / (u0 - 1) = 1 + 2 / (u0 - 1) := by field_simp [(show (0 : ℝ) < u0 - 1 by linarith).ne']; ring
      have he2 : (us + 1) / (us - 1) = 1 + 2 / (us - 1) := by field_simp [(show (0 : ℝ) < us - 1 by linarith).ne']; ring
      rw [he1, he2]
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (show (0 : ℝ) < us - 1 by linarith) (by linarith [hus_mem.2] : us - 1 ≤ u0 - 1)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  intro u hu
  refine hu0_le.trans ?_
  rcases le_total u us with hus_ge | hus_le
  · have hanti : AntitoneOn hn_fn (Set.Icc u us) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u us)
        (continuousOn_of_forall_continuousAt fun t ht => (hfn_d t (by linarith [ht.1])).continuousAt)
        (fun t ht => (hfn_d t (by rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [(hfn_d t ht_pos).deriv]
      have hφ_le : φ t ≤ 4 * (n : ℝ) := by
        rcases le_or_gt t 1 with ht1 | ht1
        · have : φ t ≤ 0 := by
            dsimp only [φ]
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (Real.exp_pos _).le
          linarith
        · exact (hφ_mono ht1.le ht.2.le).trans_eq hφ_us
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact hanti (Set.left_mem_Icc.mpr hus_ge) (Set.right_mem_Icc.mpr hus_ge) hus_ge
  · have hmono : MonotoneOn hn_fn (Set.Icc us u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc us u)
        (continuousOn_of_forall_continuousAt fun t ht => (hfn_d t (by linarith [ht.1])).continuousAt)
        (fun t ht => (hfn_d t (by rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [(hfn_d t ht_pos).deriv]
      have hφ_ge : 4 * (n : ℝ) ≤ φ t := hφ_us ▸ hφ_mono hus_gt1.le ht.1.le
      exact mul_nonneg (by positivity) (by linarith)
    exact hmono (Set.left_mem_Icc.mpr hus_le) (Set.right_mem_Icc.mpr hus_le) hus_le

/-- Universal `div8` exponential lower bound on `[0, ∞)`. -/
theorem exp_ge_of_div8' {y bLo lo : ℝ} (hy0 : 0 ≤ y) (hb0 : 0 ≤ bLo)
    (hb : bLo ≤ ∑ k ∈ Finset.range 9, (y / 8) ^ k / (Nat.factorial k : ℝ))
    (hpow : lo ≤ bLo ^ 8) : lo ≤ Real.exp y := by
  have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ y / 8 by linarith) 9
  have h8 : Real.exp y = (Real.exp (y / 8)) ^ 8 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h8]; exact hpow.trans (pow_le_pow_left₀ hb0 (hb.trans hs) 8)

/-- Universal `div8` exponential upper bound on `[0, 8]`. -/
theorem exp_le_of_div8' {y bHi hi : ℝ} (hy0 : 0 ≤ y) (hy8 : y ≤ 8)
    (hb : (∑ k ∈ Finset.range 9, (y / 8) ^ k / (Nat.factorial k : ℝ)) +
      (y / 8) ^ 9 * ((9 + 1 : ℕ) / ((Nat.factorial 9 : ℝ) * 9)) ≤ bHi)
    (hpow : bHi ^ 8 ≤ hi) : Real.exp y ≤ hi := by
  have hx0 : 0 ≤ y / 8 := by linarith
  have hbd := Real.exp_bound (x := y / 8) (by rw [abs_of_nonneg hx0]; linarith) (n := 9) (by norm_num)
  have h1 := (abs_le.mp hbd).2; rw [abs_of_nonneg hx0] at h1
  have h8 : Real.exp y = (Real.exp (y / 8)) ^ 8 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h8]; exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 8).trans hpow

private theorem tan_inv_q' {u u0 : ℝ} (hu : 0 < u) (hu0 : 0 < u0) :
    1 / u0 ^ 2 - 2 * (u - u0) / u0 ^ 3 ≤ 1 / u ^ 2 := by
  have hdiff : 1 / u ^ 2 - (1 / u0 ^ 2 - 2 * (u - u0) / u0 ^ 3) =
      (u - u0) ^ 2 * (2 * u + u0) / (u ^ 2 * u0 ^ 3) := by field_simp [hu.ne', hu0.ne']; ring
  have hnn : 0 ≤ (u - u0) ^ 2 * (2 * u + u0) / (u ^ 2 * u0 ^ 3) := by positivity
  linarith

private theorem tan_exp_q' (u u0 : ℝ) :
    Real.exp (2 * u0) * (1 + 2 * (u - u0)) ≤ Real.exp (2 * u) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * (u - u0))) (Real.exp_pos (2 * u0)).le
  rw [← Real.exp_add, show 2 * u0 + 2 * (u - u0) = 2 * u by ring] at h; linarith

/-- Universal tangent-pair curvature floor `c ≤ 2n / u^2 + α e^{2u}` for ANY `0 < αLo ≤ α ≤ αHi`. -/
theorem curvature_ge_of_tangent_pair_gen {n n0 : ℕ} {α αLo αHi c uA uB eALo eAHi eBLo : ℝ}
    (hn : n0 ≤ n) (hαLo_pos : 0 < αLo) (hα_lo : αLo ≤ α) (hα_hi : α ≤ αHi)
    (huA : 0 < uA) (huAB : uA < uB)
    (heALo : eALo ≤ Real.exp (2 * uA)) (heAHi : Real.exp (2 * uA) ≤ eAHi) (heBLo : eBLo ≤ Real.exp (2 * uB))
    (hslopeA : 2 * αHi * eAHi ≤ 4 * (n0 : ℝ) / uA ^ 3)
    (hvalMid : c ≤ 2 * (n0 : ℝ) / uB ^ 2 + αLo * eALo)
    (hslopeB : 4 * (n0 : ℝ) / uB ^ 3 ≤ 2 * αLo * eBLo) :
    ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + α * Real.exp (2 * u) := fun u hu => by
  have hα_pos : 0 < α := lt_of_lt_of_le hαLo_pos hα_lo
  have hαHi_nn : 0 ≤ αHi := (hα_pos.le).trans hα_hi
  have huB : 0 < uB := huA.trans huAB
  have hn_r : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_cast : 2 * (n0 : ℝ) / u ^ 2 ≤ 2 * (n : ℝ) / u ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
  have heAB : Real.exp (2 * uA) ≤ Real.exp (2 * uB) := Real.exp_le_exp.mpr (by linarith)
  have hinv_AB : 2 * (n0 : ℝ) / uB ^ 2 ≤ 2 * (n0 : ℝ) / uA ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos huA) (pow_le_pow_left₀ huA.le huAB.le 2)
  have heALo_pos : 0 ≤ Real.exp (2 * uA) := (Real.exp_pos _).le
  have hαA : αLo * eALo ≤ α * Real.exp (2 * uA) := by
    have h1 := mul_le_mul_of_nonneg_left heALo hαLo_pos.le
    have h2 := mul_le_mul_of_nonneg_right hα_lo heALo_pos
    linarith
  rcases le_or_gt u uA with hle1 | hgt1
  · have hinv := mul_le_mul_of_nonneg_left (tan_inv_q' hu huA) (show 0 ≤ 2 * (n0 : ℝ) by positivity)
    have hexp := mul_le_mul_of_nonneg_left (tan_exp_q' u uA) hα_pos.le
    have hslope : 2 * α * Real.exp (2 * uA) ≤ 4 * (n0 : ℝ) / uA ^ 3 := by
      have h1 : 2 * α * Real.exp (2 * uA) ≤ 2 * αHi * eAHi :=
        mul_le_mul (by linarith) heAHi heALo_pos (by positivity)
      linarith
    have hprod_nn : 0 ≤ (2 * α * Real.exp (2 * uA) - 4 * (n0 : ℝ) / uA ^ 3) * (u - uA) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hL : 2 * (n0 : ℝ) * (1 / uA ^ 2 - 2 * (u - uA) / uA ^ 3) =
        2 * (n0 : ℝ) / uA ^ 2 - (4 * (n0 : ℝ) / uA ^ 3) * (u - uA) := by ring
    have hR : 2 * (n0 : ℝ) * (1 / u ^ 2) = 2 * (n0 : ℝ) / u ^ 2 := by ring
    have hE : α * (Real.exp (2 * uA) * (1 + 2 * (u - uA))) =
        α * Real.exp (2 * uA) + 2 * α * Real.exp (2 * uA) * (u - uA) := by ring
    linarith
  · rcases le_or_gt u uB with hle2 | hgt2
    · have hinv : 2 * (n0 : ℝ) / uB ^ 2 ≤ 2 * (n0 : ℝ) / u ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hu) (pow_le_pow_left₀ hu.le hle2 2)
      have hexp : Real.exp (2 * uA) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
      have hαu : α * Real.exp (2 * uA) ≤ α * Real.exp (2 * u) := mul_le_mul_of_nonneg_left hexp hα_pos.le
      linarith
    · have hinv := mul_le_mul_of_nonneg_left (tan_inv_q' hu huB) (show 0 ≤ 2 * (n0 : ℝ) by positivity)
      have hexp := mul_le_mul_of_nonneg_left (tan_exp_q' u uB) hα_pos.le
      have hslope : 4 * (n0 : ℝ) / uB ^ 3 ≤ 2 * α * Real.exp (2 * uB) := by
        have h1a := mul_le_mul_of_nonneg_left heBLo (show 0 ≤ 2 * αLo by positivity)
        have h1b := mul_le_mul_of_nonneg_right (show 2 * αLo ≤ 2 * α by linarith) (Real.exp_pos (2 * uB)).le
        linarith
      have hprod_nn : 0 ≤ (2 * α * Real.exp (2 * uB) - 4 * (n0 : ℝ) / uB ^ 3) * (u - uB) :=
        mul_nonneg (by linarith) (by linarith)
      have hαB : α * Real.exp (2 * uA) ≤ α * Real.exp (2 * uB) := mul_le_mul_of_nonneg_left heAB hα_pos.le
      have hL : 2 * (n0 : ℝ) * (1 / uB ^ 2 - 2 * (u - uB) / uB ^ 3) =
          2 * (n0 : ℝ) / uB ^ 2 - (4 * (n0 : ℝ) / uB ^ 3) * (u - uB) := by ring
      have hR : 2 * (n0 : ℝ) * (1 / u ^ 2) = 2 * (n0 : ℝ) / u ^ 2 := by ring
      have hE : α * (Real.exp (2 * uB) * (1 + 2 * (u - uB))) =
          α * Real.exp (2 * uB) + 2 * α * Real.exp (2 * uB) * (u - uB) := by ring
      linarith

/-- Antitone `θ`-slice condition checker on `[sy_lo, sy_hi]`. -/
theorem exp_cond_of_anti' {θ c sy_lo : ℝ} (sy_hi : ℝ) {sy eHi : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (h1 : 1 < θ * sy_lo)
    (hlo : sy_lo ≤ sy) (hhi : sy ≤ sy_hi)
    (hq_lo : 2 * (1 - θ) * θ * sy_lo ^ 2 - 2 * sy_lo + 1 ≤ 0)
    (hq_hi : 2 * (1 - θ) * θ * sy_hi ^ 2 - 2 * sy_hi + 1 ≤ 0)
    (heHi : Real.exp (2 * (1 - θ) * sy_lo) ≤ eHi)
    (hchk : eHi ≤ θ ^ 2 * sy_lo * (θ * sy_lo - 1) * (1 - 4 / c)) :
    Real.exp (2 * (1 - θ) * sy) ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) := by
  have hanti := exp_div_quad_antitone hθ0 hθ1 h1 hlo hhi hq_lo hq_hi
  have hsy_pos : 0 < sy := by nlinarith
  have hθsy : 1 < θ * sy := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hlo hθ0.le)
  have hsy_lo_pos : 0 < sy_lo := by nlinarith
  have hstep : Real.exp (2 * (1 - θ) * sy) / (sy * (θ * sy - 1)) ≤ θ ^ 2 * (1 - 4 / c) := by
    have h1' : Real.exp (2 * (1 - θ) * sy_lo) / (sy_lo * (θ * sy_lo - 1)) ≤ eHi / (sy_lo * (θ * sy_lo - 1)) :=
      div_le_div_of_nonneg_right heHi (mul_nonneg hsy_lo_pos.le (by linarith))
    have h2' : eHi / (sy_lo * (θ * sy_lo - 1)) ≤ θ ^ 2 * (1 - 4 / c) := by
      rw [div_le_iff₀ (mul_pos hsy_lo_pos (by linarith))]; linarith
    exact hanti.trans (h1'.trans h2')
  have hmul := (div_le_iff₀ (mul_pos hsy_pos (by linarith))).mp hstep
  linarith

/-- Box `θ`-slice condition checker on `[sy_lo, sy_hi]`. -/
theorem exp_cond_of_box' {θ c sy_lo : ℝ} (sy_hi : ℝ) {sy eHi : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (h1 : 1 < θ * sy_lo) (hc : 4 < c)
    (hlo : sy_lo ≤ sy) (hhi : sy ≤ sy_hi)
    (heHi : Real.exp (2 * (1 - θ) * sy_hi) ≤ eHi)
    (hchk : eHi ≤ θ ^ 2 * sy_lo * (θ * sy_lo - 1) * (1 - 4 / c)) :
    Real.exp (2 * (1 - θ) * sy) ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) := by
  have h1m : 0 < 1 - 4 / c := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have he : Real.exp (2 * (1 - θ) * sy) ≤ eHi := (Real.exp_le_exp.mpr (by nlinarith)).trans heHi
  have hmono : sy_lo * (θ * sy_lo - 1) ≤ sy * (θ * sy - 1) :=
    mul_le_mul hlo (by nlinarith) (by linarith) (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (sq_nonneg θ)) h1m.le
  linarith

/-- Monotonicity of `N ↦ N (N + 2) / (N + 6)^2` for `N > 0`. -/
theorem mid_ratio_mono' {N0 N B_hi : ℝ} (hN0 : 0 < N0) (hN : N0 ≤ N)
    (hmid : B_hi * (N0 + 6) ^ 2 < N0 * (N0 + 2)) : B_hi * (N + 6) ^ 2 < N * (N + 2) := by
  have hN_pos : 0 < N := lt_of_lt_of_le hN0 hN
  have hratio : N0 * (N0 + 2) / (N0 + 6) ^ 2 ≤ N * (N + 2) / (N + 6) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity))]
    have hdiff : N * (N + 2) * (N0 + 6) ^ 2 - N0 * (N0 + 2) * (N + 6) ^ 2 =
        (N - N0) * (10 * N * N0 + 36 * N + 36 * N0 + 72) := by ring
    have hnn : 0 ≤ (N - N0) * (10 * N * N0 + 36 * N + 36 * N0 + 72) := mul_nonneg (by linarith) (by positivity)
    linarith only [hdiff, hnn]
  have hB_lt : B_hi < N0 * (N0 + 2) / (N0 + 6) ^ 2 := (lt_div_iff₀ (sq_pos_of_pos (by positivity))).mpr hmid
  exact (lt_div_iff₀ (sq_pos_of_pos (by positivity))).mp (lt_of_lt_of_le hB_lt hratio)

/-- Elementary `s ≥ 3/2 ⇒ 8 * s^2 ≤ exp(2s)` for sharpening the Brascamp–Lieb envelope (`6×`/`2×`)! -/
theorem exp_two_s_ge_8_sq {s : ℝ} (hs : 3 / 2 ≤ s) :
    8 * s ^ 2 ≤ Real.exp (2 * s) := by
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * s by linarith) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have hpoly : 8 * s ^ 2 ≤
      1 + 2 * s + (2 * s) ^ 2 / 2 + (2 * s) ^ 3 / 6 + (2 * s) ^ 4 / 24 + (2 * s) ^ 5 / 120 := by
    have hdiff : (1 + 2 * s + (2 * s) ^ 2 / 2 + (2 * s) ^ 3 / 6 + (2 * s) ^ 4 / 24 + (2 * s) ^ 5 / 120) -
        8 * s ^ 2 =
        (4 / 15 : ℝ) * (s - 3 / 2) ^ 5 + (8 / 3 : ℝ) * (s - 3 / 2) ^ 4 + (34 / 3 : ℝ) * (s - 3 / 2) ^ 3 +
          18 * (s - 3 / 2) ^ 2 + (35 / 4 : ℝ) * (s - 3 / 2) + 2 / 5 := by ring
    have ht : 0 ≤ s - 3 / 2 := by linarith
    have hnn : 0 ≤ (4 / 15 : ℝ) * (s - 3 / 2) ^ 5 + (8 / 3 : ℝ) * (s - 3 / 2) ^ 4 +
        (34 / 3 : ℝ) * (s - 3 / 2) ^ 3 + 18 * (s - 3 / 2) ^ 2 + (35 / 4 : ℝ) * (s - 3 / 2) + 2 / 5 := by positivity
    linarith
  linarith

/-- Elementary `(12 / 5) * √M * √X * X^2 ≤ (M + X)^3` for all `M > 0, X > 0`. -/
theorem twelve_fifths_sqrt_le_cube {M X : ℝ} (hM : 0 < M) (hX : 0 < X) :
    (12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2 ≤ (M + X) ^ 3 := by
  have hsq : ((12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2 ≤ ((M + X) ^ 3) ^ 2 := by
    have hL : ((12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2 = (144 / 25 : ℝ) * M * X ^ 5 := by
      calc ((12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2
          = (144 / 25 : ℝ) * Real.sqrt M ^ 2 * Real.sqrt X ^ 2 * X ^ 4 := by ring
        _ = (144 / 25 : ℝ) * M * X * X ^ 4 := by rw [Real.sq_sqrt hM.le, Real.sq_sqrt hX.le]
        _ = (144 / 25 : ℝ) * M * X ^ 5 := by ring
    have hR : ((M + X) ^ 3) ^ 2 - (144 / 25 : ℝ) * M * X ^ 5 =
        M ^ 6 + 6 * M ^ 5 * X + 15 * M ^ 4 * X ^ 2 + 20 * M ^ 3 * X ^ 3 +
          15 * M ^ 2 * X ^ 4 + (6 / 25 : ℝ) * M * X ^ 5 + X ^ 6 := by ring
    have hnn : 0 ≤ M ^ 6 + 6 * M ^ 5 * X + 15 * M ^ 4 * X ^ 2 + 20 * M ^ 3 * X ^ 3 +
        15 * M ^ 2 * X ^ 4 + (6 / 25 : ℝ) * M * X ^ 5 + X ^ 6 := by positivity
    linarith
  nlinarith [show 0 ≤ (12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2 by positivity,
    show 0 ≤ (M + X) ^ 3 by positivity]

end

#print axioms V3_ge_V2_sub_V2_prev
#print axioms jensenPoly_deg4_hyperbolic_of_two_sided_V3
#print axioms h_n_ge_of_u0_gen
#print axioms curvature_ge_of_tangent_pair_gen
#print axioms exp_two_s_ge_8_sq
#print axioms twelve_fifths_sqrt_le_cube

end ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge
