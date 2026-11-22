module

public import RiemannHypothesis.Research.PolyaChebyshevMomentEngine
public import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge

@[expose] public section

-- ============================================================================
-- SECTION 1: POLYNOMIAL BUILDING BLOCKS `Q_0..Q_4`, `E_0..E_4` & `r_k^(0..4)`
-- ============================================================================

/-- Exponential coordinate `x(u) = π e^{2u}` for Pólya's kernel. -/
noncomputable def polyaXVar (u : ℝ) : ℝ := Real.pi * Real.exp (2 * u)

/-- Shifted factor `y(u) = x(u) - 3/2` appearing in the `m = 1` term `T_1(u)`. -/
noncomputable def polyaYVar (u : ℝ) : ℝ := polyaXVar u - 3 / 2

/-- Exponential shift `a_k = (k + 2)^2 - 1` for the `(k + 2)`-th Pólya ratio term `T_{k+2} / T_1`. -/
noncomputable def polyaAShift (k : ℕ) : ℝ := ((k + 2 : ℕ) : ℝ) ^ 2 - 1

/-- Numerator polynomials `Q_j(x)` (`j = 0..4`) satisfying `d^j/du^j (1/y) = (-1)^j Q_j(x) / y^{j+1}`. -/
def polyaQPoly : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => 2 * x
  | 2 => fun x => 6 * x + 4 * x ^ 2
  | 3 => fun x => 18 * x + 48 * x ^ 2 + 8 * x ^ 3
  | _ => fun x => 54 * x + 396 * x ^ 2 + 264 * x ^ 3 + 16 * x ^ 4

/-- Polynomials `E_j(z)` (`j = 0..4`) satisfying `d^j/du^j e^{-a x} = (-1)^j E_j(a x) e^{-a x}`. -/
def polyaEPoly : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun z => 2 * z
  | 2 => fun z => 4 * z ^ 2 - 4 * z
  | 3 => fun z => 8 * z ^ 3 - 24 * z ^ 2 + 8 * z
  | _ => fun z => 16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z

/-- `j`-th derivative `(-1)^j Q_j(x) / y^{j+1}` of `1 / y(u)`. -/
noncomputable def polyaQTerm (j : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ j * polyaQPoly j (polyaXVar u) / (polyaYVar u) ^ (j + 1)

/-- `j`-th derivative `(-1)^j E_j(a x) e^{-a x}` of `e^{-a x(u)}`. -/
noncomputable def polyaETerm (j : ℕ) (a u : ℝ) : ℝ :=
  (-1 : ℝ) ^ j * polyaEPoly j (a * polyaXVar u) * Real.exp (-(a * polyaXVar u))

/-- Explicit `j`-th derivative `r_k^{(j)}(u)` of `r_k(u) = polyaTerm (k + 1) u / polyaTerm 0 u`. -/
noncomputable def polyaRTerm : ℕ → ℕ → ℝ → ℝ
  | 0, k, u =>
    let m : ℝ := ((k + 2 : ℕ) : ℝ); let a := polyaAShift k
    m ^ 4 * polyaETerm 0 a u + (3 / 2 : ℝ) * m ^ 2 * a * (polyaQTerm 0 u * polyaETerm 0 a u)
  | 1, k, u =>
    let m : ℝ := ((k + 2 : ℕ) : ℝ); let a := polyaAShift k
    m ^ 4 * polyaETerm 1 a u + (3 / 2 : ℝ) * m ^ 2 * a *
      (polyaQTerm 1 u * polyaETerm 0 a u + polyaQTerm 0 u * polyaETerm 1 a u)
  | 2, k, u =>
    let m : ℝ := ((k + 2 : ℕ) : ℝ); let a := polyaAShift k
    m ^ 4 * polyaETerm 2 a u + (3 / 2 : ℝ) * m ^ 2 * a *
      (polyaQTerm 2 u * polyaETerm 0 a u + 2 * polyaQTerm 1 u * polyaETerm 1 a u +
        polyaQTerm 0 u * polyaETerm 2 a u)
  | 3, k, u =>
    let m : ℝ := ((k + 2 : ℕ) : ℝ); let a := polyaAShift k
    m ^ 4 * polyaETerm 3 a u + (3 / 2 : ℝ) * m ^ 2 * a *
      (polyaQTerm 3 u * polyaETerm 0 a u + 3 * polyaQTerm 2 u * polyaETerm 1 a u +
        3 * polyaQTerm 1 u * polyaETerm 2 a u + polyaQTerm 0 u * polyaETerm 3 a u)
  | _, k, u =>
    let m : ℝ := ((k + 2 : ℕ) : ℝ); let a := polyaAShift k
    m ^ 4 * polyaETerm 4 a u + (3 / 2 : ℝ) * m ^ 2 * a *
      (polyaQTerm 4 u * polyaETerm 0 a u + 4 * polyaQTerm 3 u * polyaETerm 1 a u +
        6 * polyaQTerm 2 u * polyaETerm 2 a u + 4 * polyaQTerm 1 u * polyaETerm 3 a u +
        polyaQTerm 0 u * polyaETerm 4 a u)

/-- Termwise-summed `j`-th derivative `R^{(j)}(u) = ∑_{k=0}^∞ r_k^{(j)}(u)` of `R = Φ_*/T_1 - 1`. -/
noncomputable def polyaRSeries (j : ℕ) (u : ℝ) : ℝ := ∑' k : ℕ, polyaRTerm j k u

/-- Exact 4th derivative `L_1''''(u)` of the leading term `log(polyaTerm 0 u)`. -/
noncomputable def polyaL1Deriv4 (u : ℝ) : ℝ :=
  -16 * polyaXVar u - 24 * polyaXVar u * (polyaXVar u ^ 2 + 6 * polyaXVar u + 9 / 4) / (polyaYVar u) ^ 4

/-- Exact 4th derivative `(log(1 + R))''''(u)` expressed in terms of `R^{(0..4)}`. -/
noncomputable def polyaLog1RDeriv4 (u : ℝ) : ℝ :=
  let R := polyaRSeries 0 u; let R1 := polyaRSeries 1 u; let R2 := polyaRSeries 2 u
  let R3 := polyaRSeries 3 u; let R4 := polyaRSeries 4 u
  R4 / (1 + R) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R) ^ 2 +
    12 * R2 * R1 ^ 2 / (1 + R) ^ 3 - 6 * R1 ^ 4 / (1 + R) ^ 4

-- ============================================================================
-- SECTION 2: COORDINATE BOUNDS & ELEMENTAL DERIVATIVES
-- ============================================================================

theorem polyaXVar_ge_five_halves {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    5 / 2 < polyaXVar u ∧ 1 < polyaYVar u := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hexp : (4 / 5 : ℝ) < Real.exp (2 * u) := by
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 5 : ℝ)); linarith
    exact h1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hx : 5 / 2 < polyaXVar u := by unfold polyaXVar; nlinarith
  exact ⟨hx, by unfold polyaYVar; linarith⟩

theorem polyaXVar_ge_pi_d4 {u : ℝ} (hu : 0 ≤ u) :
    (3.1415 : ℝ) < polyaXVar u ∧ (1.6415 : ℝ) < polyaYVar u := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have hx : (3.1415 : ℝ) < polyaXVar u := by unfold polyaXVar; nlinarith
  exact ⟨hx, by unfold polyaYVar; linarith⟩

theorem polyaAShift_ge (k : ℕ) :
    3 ≤ polyaAShift k ∧ ((k + 2 : ℕ) : ℝ) ^ 2 ≤ (4 / 3 : ℝ) * polyaAShift k ∧
    3 + 4 * (k : ℝ) ≤ polyaAShift k := by
  unfold polyaAShift
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Helper: `z^d * exp(-z / 3) ≤ 3^d * d!` for `z ≥ 0`. -/
theorem pow_mul_exp_neg_third_le (d : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z ^ d * Real.exp (-(z / 3)) ≤ (3 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
  have h1 : (z / 3) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (z / 3) := by
    have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hz (by norm_num : (0 : ℝ) ≤ 3)) (d + 1)
    exact (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg (div_nonneg hz (by norm_num)) j)
      (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ d := pow_pos (by norm_num) d
  have hmul : z ^ d / (3 : ℝ) ^ d ≤ Real.exp (z / 3) * (Nat.factorial d : ℝ) := by
    rw [← div_pow]; exact (div_le_iff₀ hfac_pos).mp h1
  have h2 : z ^ d ≤ (3 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (z / 3) := by
    calc z ^ d ≤ Real.exp (z / 3) * (Nat.factorial d : ℝ) * (3 : ℝ) ^ d := (div_le_iff₀ h3pos).mp hmul
      _ = (3 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (z / 3) := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos (z / 3))).mpr h2

private theorem hasDerivAt_polyaXVar (u : ℝ) : HasDerivAt polyaXVar (2 * polyaXVar u) u := by
  unfold polyaXVar
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  refine (h2.exp.const_mul Real.pi).congr_deriv ?_; ring

private theorem hasDerivAt_polyaYVar (u : ℝ) : HasDerivAt polyaYVar (2 * polyaXVar u) u := by
  unfold polyaYVar
  simpa using (hasDerivAt_polyaXVar u).sub_const (3 / 2 : ℝ)

private theorem hasDerivAt_polyaQTerm {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    HasDerivAt (polyaQTerm 0) (polyaQTerm 1 u) u ∧
    HasDerivAt (polyaQTerm 1) (polyaQTerm 2 u) u ∧
    HasDerivAt (polyaQTerm 2) (polyaQTerm 3 u) u ∧
    HasDerivAt (polyaQTerm 3) (polyaQTerm 4 u) u := by
  have hy : polyaYVar u ≠ 0 := by linarith [(polyaXVar_ge_five_halves hu).2]
  have hx := hasDerivAt_polyaXVar u
  have hyD := hasDerivAt_polyaYVar u
  have hxy : polyaYVar u = polyaXVar u - 3 / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold polyaQTerm; simp only [polyaQPoly, pow_zero, pow_one, one_mul, zero_add]
    refine ((hasDerivAt_const u (1 : ℝ)).div hyD hy).congr_deriv ?_
    field_simp [hy]; ring
  · unfold polyaQTerm; simp only [polyaQPoly, pow_one]
    have hnum : HasDerivAt (fun t => -1 * (2 * polyaXVar t)) (-4 * polyaXVar u) u := by
      refine ((hx.const_mul 2).const_mul (-1)).congr_deriv ?_; ring
    have hden : HasDerivAt (fun t => polyaYVar t ^ 2) (2 * polyaYVar u * (2 * polyaXVar u)) u := by
      refine (hyD.pow 2).congr_deriv ?_; ring
    refine (hnum.div hden (pow_ne_zero 2 hy)).congr_deriv ?_
    field_simp [hy]; rw [hxy]; ring
  · unfold polyaQTerm; simp only [polyaQPoly]
    have hnum : HasDerivAt (fun t => (-1 : ℝ) ^ 2 * (6 * polyaXVar t + 4 * polyaXVar t ^ 2))
        (12 * polyaXVar u + 16 * polyaXVar u ^ 2) u := by
      refine (((hx.const_mul 6).add ((hx.pow 2).const_mul 4)).const_mul ((-1 : ℝ) ^ 2)).congr_deriv ?_
      norm_num; ring
    have hden : HasDerivAt (fun t => polyaYVar t ^ 3) (3 * polyaYVar u ^ 2 * (2 * polyaXVar u)) u := by
      refine (hyD.pow 3).congr_deriv ?_; norm_num
    refine (hnum.div hden (pow_ne_zero 3 hy)).congr_deriv ?_
    field_simp [hy]; rw [hxy]; ring
  · unfold polyaQTerm; simp only [polyaQPoly]
    have hnum : HasDerivAt (fun t => (-1 : ℝ) ^ 3 *
          (18 * polyaXVar t + 48 * polyaXVar t ^ 2 + 8 * polyaXVar t ^ 3))
        (-(36 * polyaXVar u + 192 * polyaXVar u ^ 2 + 48 * polyaXVar u ^ 3)) u := by
      refine ((((hx.const_mul 18).add ((hx.pow 2).const_mul 48)).add ((hx.pow 3).const_mul 8)).const_mul
        ((-1 : ℝ) ^ 3)).congr_deriv ?_
      norm_num; ring
    have hden : HasDerivAt (fun t => polyaYVar t ^ 4) (4 * polyaYVar u ^ 3 * (2 * polyaXVar u)) u := by
      refine (hyD.pow 4).congr_deriv ?_; norm_num
    refine (hnum.div hden (pow_ne_zero 4 hy)).congr_deriv ?_
    field_simp [hy]; rw [hxy]; ring

private theorem hasDerivAt_polyaETerm (a u : ℝ) :
    HasDerivAt (polyaETerm 0 a) (polyaETerm 1 a u) u ∧
    HasDerivAt (polyaETerm 1 a) (polyaETerm 2 a u) u ∧
    HasDerivAt (polyaETerm 2 a) (polyaETerm 3 a u) u ∧
    HasDerivAt (polyaETerm 3 a) (polyaETerm 4 a u) u := by
  have hz : HasDerivAt (fun t => a * polyaXVar t) (2 * (a * polyaXVar u)) u := by
    refine ((hasDerivAt_polyaXVar u).const_mul a).congr_deriv ?_; ring
  have hex : HasDerivAt (fun t => Real.exp (-(a * polyaXVar t)))
      (Real.exp (-(a * polyaXVar u)) * -(2 * (a * polyaXVar u))) u := hz.neg.exp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold polyaETerm; simp only [polyaEPoly, pow_zero, pow_one, one_mul]
    refine hex.congr_deriv ?_; ring
  · unfold polyaETerm; simp only [polyaEPoly, pow_one]
    have h1 : HasDerivAt (fun t => -1 * (2 * (a * polyaXVar t))) (-4 * (a * polyaXVar u)) u := by
      refine ((hz.const_mul 2).const_mul (-1)).congr_deriv ?_; ring
    refine (h1.mul hex).congr_deriv ?_; ring
  · unfold polyaETerm; simp only [polyaEPoly]
    have h1 : HasDerivAt (fun t => (-1 : ℝ) ^ 2 * (4 * (a * polyaXVar t) ^ 2 - 4 * (a * polyaXVar t)))
        (16 * (a * polyaXVar u) ^ 2 - 8 * (a * polyaXVar u)) u := by
      refine ((((hz.pow 2).const_mul 4).sub (hz.const_mul 4)).const_mul ((-1 : ℝ) ^ 2)).congr_deriv ?_
      norm_num; ring
    refine (h1.mul hex).congr_deriv ?_; ring
  · unfold polyaETerm; simp only [polyaEPoly]
    have h1 : HasDerivAt (fun t => (-1 : ℝ) ^ 3 *
          (8 * (a * polyaXVar t) ^ 3 - 24 * (a * polyaXVar t) ^ 2 + 8 * (a * polyaXVar t)))
        (-(48 * (a * polyaXVar u) ^ 3 - 96 * (a * polyaXVar u) ^ 2 + 16 * (a * polyaXVar u))) u := by
      refine (((((hz.pow 3).const_mul 8).sub ((hz.pow 2).const_mul 24)).add (hz.const_mul 8)).const_mul
        ((-1 : ℝ) ^ 3)).congr_deriv ?_
      norm_num; ring
    refine (h1.mul hex).congr_deriv ?_; ring

private theorem hasDerivAt_polyaRTerm (k : ℕ) {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    HasDerivAt (polyaRTerm 0 k) (polyaRTerm 1 k u) u ∧
    HasDerivAt (polyaRTerm 1 k) (polyaRTerm 2 k u) u ∧
    HasDerivAt (polyaRTerm 2 k) (polyaRTerm 3 k u) u ∧
    HasDerivAt (polyaRTerm 3 k) (polyaRTerm 4 k u) u := by
  have ⟨hq0, hq1, hq2, hq3⟩ := hasDerivAt_polyaQTerm hu
  have ⟨he0, he1, he2, he3⟩ := hasDerivAt_polyaETerm (polyaAShift k) u
  set m : ℝ := ((k + 2 : ℕ) : ℝ); set a := polyaAShift k; set c := (3 / 2 : ℝ) * m ^ 2 * a
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((he0.const_mul (m ^ 4)).add ((hq0.mul he0).const_mul c)).congr_deriv ?_
    simp only [polyaRTerm, m, a, c]
  · refine ((he1.const_mul (m ^ 4)).add (((hq1.mul he0).add (hq0.mul he1)).const_mul c)).congr_deriv ?_
    simp only [polyaRTerm, m, a, c]; ring
  · refine ((he2.const_mul (m ^ 4)).add
      ((((hq2.mul he0).add ((hq1.const_mul 2).mul he1)).add (hq0.mul he2)).const_mul c)).congr_deriv ?_
    simp only [polyaRTerm, m, a, c]; ring
  · refine ((he3.const_mul (m ^ 4)).add
      (((((hq3.mul he0).add ((hq2.const_mul 3).mul he1)).add ((hq1.const_mul 3).mul he2)).add
        (hq0.mul he3)).const_mul c)).congr_deriv ?_
    simp only [polyaRTerm, m, a, c]; ring

-- ============================================================================
-- SECTION 3: SUMMABILITY, TERMWISE DIFFERENTIATION & `log Φ_*` 4TH DERIVATIVE
-- ============================================================================

private theorem summable_exp_neg_aShift {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * polyaAShift k)) := by
  have hgeo : Summable (fun k : ℕ => (Real.exp (-4 * c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    (hgeo.mul_left (Real.exp (-3 * c)))
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h3 := (polyaAShift_ge k).2.2; nlinarith

private theorem abs_add_scaled_le {A B x y A' B' X Y : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAA : A ≤ A') (hBB : B ≤ B')
    (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |A * x + B * y| ≤ A' * X + B' * Y := by
  calc |A * x + B * y| ≤ |A * x| + |B * y| := abs_add_le _ _
    _ = A * |x| + B * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
    _ ≤ A' * X + B' * Y := add_le_add (mul_le_mul hAA hx (abs_nonneg _) (hA.trans hAA))
        (mul_le_mul hBB hy (abs_nonneg _) (hB.trans hBB))

private theorem rTerm_local_bound (j : ℕ) {u₀ : ℝ} (hu₀ : -(1 / 10 : ℝ) < u₀) :
    ∃ (r c₀ M : ℝ), 0 < r ∧ 0 < c₀ ∧ 0 ≤ M ∧
      (∀ u ∈ Metric.ball u₀ r, -(1 / 10 : ℝ) < u) ∧
      (∀ (k : ℕ) (u : ℝ), u ∈ Metric.ball u₀ r → ‖polyaRTerm j k u‖ ≤ M * Real.exp (-c₀ * polyaAShift k)) := by
  let r : ℝ := (u₀ + 1 / 10) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hball_sub : ∀ u ∈ Metric.ball u₀ r, -(1 / 10 : ℝ) < u ∧ u ≤ u₀ + r := fun u hu => by
    have hd : |u - u₀| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    exact ⟨by dsimp only [r] at hd ⊢; linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
  let Xmax : ℝ := polyaXVar (u₀ + r)
  have hXmax_ge : 5 / 2 ≤ Xmax := by
    have := (polyaXVar_ge_five_halves (show -(1 / 10 : ℝ) < u₀ + r by linarith)).1; linarith
  let Qmax : ℝ := 1000 * Xmax ^ 4
  have hQmax : ∀ (i : ℕ) (u : ℝ), u ∈ Metric.ball u₀ r → |polyaQTerm i u| ≤ Qmax := fun i u hu => by
    have ⟨hlo, hhi⟩ := hball_sub u hu
    have ⟨hx_gt, hy_gt⟩ := polyaXVar_ge_five_halves hlo
    have hx_le : polyaXVar u ≤ Xmax := by
      unfold polyaXVar Xmax
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos.le
    have hy_pos : 0 < polyaYVar u := by linarith
    have hy1 : (1 : ℝ) ≤ (polyaYVar u) ^ (i + 1) := one_le_pow₀ hy_gt.le
    unfold polyaQTerm
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hy_pos _)]
    refine (div_le_self (abs_nonneg _) hy1).trans ?_
    have hp2 := pow_le_pow_left₀ (by linarith) hx_le 2
    have hp3 := pow_le_pow_left₀ (by linarith) hx_le 3
    have hp4 := pow_le_pow_left₀ (by linarith) hx_le 4
    have hX1 : 1 ≤ Xmax := by linarith
    have hX2 : Xmax ≤ Xmax ^ 2 := by nlinarith
    have hX3 : Xmax ^ 2 ≤ Xmax ^ 3 := by nlinarith
    have hX4 : Xmax ^ 3 ≤ Xmax ^ 4 := by nlinarith
    match i with
    | 0 => simp only [polyaQPoly, Qmax]; rw [abs_of_pos (by norm_num)]; linarith
    | 1 => simp only [polyaQPoly, Qmax]; rw [abs_of_pos (by positivity)]; linarith
    | 2 => simp only [polyaQPoly, Qmax]; rw [abs_of_pos (by positivity)]; linarith
    | 3 => simp only [polyaQPoly, Qmax]; rw [abs_of_pos (by positivity)]; linarith
    | _ + 4 => simp only [polyaQPoly, Qmax]; rw [abs_of_pos (by positivity)]; linarith
  have hEmax : ∀ (i k : ℕ) (u : ℝ), u ∈ Metric.ball u₀ r →
      |polyaETerm i (polyaAShift k) u| ≤
        200 * (polyaAShift k * polyaXVar u) ^ 4 * Real.exp (-(polyaAShift k * polyaXVar u)) := fun i k u hu => by
    have hx_gt := (polyaXVar_ge_five_halves (hball_sub u hu).1).1
    have ha_ge := (polyaAShift_ge k).1
    set z := polyaAShift k * polyaXVar u
    have hz_ge : 1 ≤ z := by dsimp only [z]; nlinarith
    unfold polyaETerm
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    match i with
    | 0 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg z, sq_nonneg (z ^ 2 - 1)]
    | 1 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg z, sq_nonneg (z - 1), sq_nonneg (z ^ 2 - 1)]
    | 2 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg z, sq_nonneg (z - 1), sq_nonneg (z ^ 2 - 1)]
    | 3 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg z, sq_nonneg (z - 1), sq_nonneg (z ^ 2 - 1)]
    | _ + 4 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg z, sq_nonneg (z - 1), sq_nonneg (z ^ 2 - 1)]
  let Cfac : ℝ := ((2 + 2 * (16 * Qmax)) * 200) * ((3 : ℝ) ^ 6 * (Nat.factorial 6 : ℝ))
  refine ⟨r, 5 / 3, Cfac, hr, by norm_num, by positivity, fun u hu => (hball_sub u hu).1, fun k u hu => ?_⟩
  have hx_gt := (polyaXVar_ge_five_halves (hball_sub u hu).1).1
  have ⟨ha_ge, hm_le, _⟩ := polyaAShift_ge k
  set m : ℝ := ((k + 2 : ℕ) : ℝ); set a := polyaAShift k; set z := a * polyaXVar u
  have hz_pos : 0 ≤ z := by dsimp only [z]; nlinarith
  have hm4 : m ^ 4 ≤ 2 * a ^ 2 := by nlinarith
  have hm2a : (3 / 2 : ℝ) * m ^ 2 * a ≤ 2 * a ^ 2 := by nlinarith
  have haz : a ^ 2 * z ^ 4 ≤ z ^ 6 := by
    have ha_le : a ≤ z := by dsimp only [z]; nlinarith
    have ha2 : a ^ 2 ≤ z ^ 2 := by nlinarith
    calc a ^ 2 * z ^ 4 ≤ z ^ 2 * z ^ 4 := mul_le_mul_of_nonneg_right ha2 (by positivity)
      _ = z ^ 6 := by ring
  have hze : z ^ 6 * Real.exp (-z) ≤ ((3 : ℝ) ^ 6 * (Nat.factorial 6 : ℝ)) * Real.exp (-(5 / 3 : ℝ) * a) := by
    have hsplit : Real.exp (-z) = Real.exp (-(z / 3)) * Real.exp (-(2 * z / 3)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-(2 * z / 3)) ≤ Real.exp (-(5 / 3 : ℝ) * a) :=
      Real.exp_le_exp.mpr (by dsimp only [z]; nlinarith)
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul (pow_mul_exp_neg_third_le 6 hz_pos) hexp2 (Real.exp_pos _).le (by positivity)
  have hQnn : 0 ≤ Qmax := by positivity
  set E := 200 * z ^ 4 * Real.exp (-z)
  have hEnn : 0 ≤ E := by positivity
  have hqe : ∀ i₁ i₂ : ℕ, |polyaQTerm i₁ u * polyaETerm i₂ a u| ≤ Qmax * E := fun i₁ i₂ => by
    rw [abs_mul]; exact mul_le_mul (hQmax i₁ u hu) (hEmax i₂ k u hu) (abs_nonneg _) hQnn
  have hQE_nn : 0 ≤ Qmax * E := mul_nonneg hQnn hEnn
  have hstep : ‖polyaRTerm j k u‖ ≤ (2 + 2 * (16 * Qmax)) * a ^ 2 * E := by
    rw [Real.norm_eq_abs]
    have hcombine : ∀ {e s : ℝ}, |e| ≤ E → |s| ≤ 16 * Qmax * E →
        |m ^ 4 * e + (3 / 2 : ℝ) * m ^ 2 * a * s| ≤ (2 + 2 * (16 * Qmax)) * a ^ 2 * E := fun {e s} he hs => by
      have h1 := abs_add_scaled_le (by positivity : 0 ≤ m ^ 4) (by positivity : 0 ≤ (3 / 2 : ℝ) * m ^ 2 * a)
        hm4 hm2a he hs
      linarith
    match j with
    | 0 =>
      simp only [polyaRTerm]
      exact hcombine (hEmax 0 k u hu) ((hqe 0 0).trans (by linarith))
    | 1 =>
      simp only [polyaRTerm]
      refine hcombine (hEmax 1 k u hu) ?_
      linarith [abs_add_le (polyaQTerm 1 u * polyaETerm 0 a u) (polyaQTerm 0 u * polyaETerm 1 a u),
        hqe 1 0, hqe 0 1]
    | 2 =>
      simp only [polyaRTerm]
      refine hcombine (hEmax 2 k u hu) ?_
      have h2 : |2 * polyaQTerm 1 u * polyaETerm 1 a u| ≤ 2 * (Qmax * E) := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (hqe 1 1) (by norm_num)
      linarith [abs_add_le (polyaQTerm 2 u * polyaETerm 0 a u + 2 * polyaQTerm 1 u * polyaETerm 1 a u)
          (polyaQTerm 0 u * polyaETerm 2 a u),
        abs_add_le (polyaQTerm 2 u * polyaETerm 0 a u) (2 * polyaQTerm 1 u * polyaETerm 1 a u),
        hqe 2 0, h2, hqe 0 2]
    | 3 =>
      simp only [polyaRTerm]
      refine hcombine (hEmax 3 k u hu) ?_
      have h3a : |3 * polyaQTerm 2 u * polyaETerm 1 a u| ≤ 3 * (Qmax * E) := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left (hqe 2 1) (by norm_num)
      have h3b : |3 * polyaQTerm 1 u * polyaETerm 2 a u| ≤ 3 * (Qmax * E) := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left (hqe 1 2) (by norm_num)
      linarith [abs_add_le (polyaQTerm 3 u * polyaETerm 0 a u + 3 * polyaQTerm 2 u * polyaETerm 1 a u +
            3 * polyaQTerm 1 u * polyaETerm 2 a u) (polyaQTerm 0 u * polyaETerm 3 a u),
        abs_add_le (polyaQTerm 3 u * polyaETerm 0 a u + 3 * polyaQTerm 2 u * polyaETerm 1 a u)
          (3 * polyaQTerm 1 u * polyaETerm 2 a u),
        abs_add_le (polyaQTerm 3 u * polyaETerm 0 a u) (3 * polyaQTerm 2 u * polyaETerm 1 a u),
        hqe 3 0, h3a, h3b, hqe 0 3]
    | _ + 4 =>
      simp only [polyaRTerm]
      refine hcombine (hEmax 4 k u hu) ?_
      have h4a : |4 * polyaQTerm 3 u * polyaETerm 1 a u| ≤ 4 * (Qmax * E) := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left (hqe 3 1) (by norm_num)
      have h6b : |6 * polyaQTerm 2 u * polyaETerm 2 a u| ≤ 6 * (Qmax * E) := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        exact mul_le_mul_of_nonneg_left (hqe 2 2) (by norm_num)
      have h4c : |4 * polyaQTerm 1 u * polyaETerm 3 a u| ≤ 4 * (Qmax * E) := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left (hqe 1 3) (by norm_num)
      linarith [abs_add_le (polyaQTerm 4 u * polyaETerm 0 a u + 4 * polyaQTerm 3 u * polyaETerm 1 a u +
            6 * polyaQTerm 2 u * polyaETerm 2 a u + 4 * polyaQTerm 1 u * polyaETerm 3 a u)
          (polyaQTerm 0 u * polyaETerm 4 a u),
        abs_add_le (polyaQTerm 4 u * polyaETerm 0 a u + 4 * polyaQTerm 3 u * polyaETerm 1 a u +
            6 * polyaQTerm 2 u * polyaETerm 2 a u) (4 * polyaQTerm 1 u * polyaETerm 3 a u),
        abs_add_le (polyaQTerm 4 u * polyaETerm 0 a u + 4 * polyaQTerm 3 u * polyaETerm 1 a u)
          (6 * polyaQTerm 2 u * polyaETerm 2 a u),
        abs_add_le (polyaQTerm 4 u * polyaETerm 0 a u) (4 * polyaQTerm 3 u * polyaETerm 1 a u),
        hqe 4 0, h4a, h6b, h4c, hqe 0 4]
  refine hstep.trans ?_
  calc (2 + 2 * (16 * Qmax)) * a ^ 2 * E
      = ((2 + 2 * (16 * Qmax)) * 200) * ((a ^ 2 * z ^ 4) * Real.exp (-z)) := by dsimp only [E]; ring
    _ ≤ ((2 + 2 * (16 * Qmax)) * 200) * (z ^ 6 * Real.exp (-z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haz (Real.exp_pos _).le) (by nlinarith)
    _ ≤ ((2 + 2 * (16 * Qmax)) * 200) * (((3 : ℝ) ^ 6 * (Nat.factorial 6 : ℝ)) * Real.exp (-(5 / 3 : ℝ) * a)) :=
        mul_le_mul_of_nonneg_left hze (by nlinarith)
    _ = Cfac * Real.exp (-(5 / 3 : ℝ) * a) := by dsimp only [Cfac]; ring

theorem polyaRSeries_summable_and_hasDerivAt {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    (∀ j : ℕ, Summable (fun k => polyaRTerm j k u)) ∧
    HasDerivAt (polyaRSeries 0) (polyaRSeries 1 u) u ∧
    HasDerivAt (polyaRSeries 1) (polyaRSeries 2 u) u ∧
    HasDerivAt (polyaRSeries 2) (polyaRSeries 3 u) u ∧
    HasDerivAt (polyaRSeries 3) (polyaRSeries 4 u) u := by
  have hsum : ∀ j : ℕ, Summable (fun k => polyaRTerm j k u) := fun j => by
    obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := rTerm_local_bound j hu
    exact Summable.of_norm_bounded ((summable_exp_neg_aShift hc₀).mul_left M)
      (fun k => hbd k u (Metric.mem_ball_self hr))
  have hstep : ∀ (j₁ j₂ : ℕ),
      (∀ (k : ℕ) (t : ℝ), -(1 / 10 : ℝ) < t → HasDerivAt (polyaRTerm j₁ k) (polyaRTerm j₂ k t) t) →
      HasDerivAt (polyaRSeries j₁) (polyaRSeries j₂ u) u := fun j₁ j₂ hder => by
    obtain ⟨r, c₀, M, hr, hc₀, _, hsub, hbd⟩ := rTerm_local_bound j₂ hu
    exact hasDerivAt_tsum_of_isPreconnected ((summable_exp_neg_aShift hc₀).mul_left M)
      Metric.isOpen_ball (convex_ball u r).isPreconnected
      (fun k t ht => hder k t (hsub t ht)) hbd (Metric.mem_ball_self hr) (hsum j₁) (Metric.mem_ball_self hr)
  exact ⟨hsum,
    hstep 0 1 (fun k _ ht => (hasDerivAt_polyaRTerm k ht).1),
    hstep 1 2 (fun k _ ht => (hasDerivAt_polyaRTerm k ht).2.1),
    hstep 2 3 (fun k _ ht => (hasDerivAt_polyaRTerm k ht).2.2.1),
    hstep 3 4 (fun k _ ht => (hasDerivAt_polyaRTerm k ht).2.2.2)⟩

private theorem polyaTerm_zero_eq (u : ℝ) :
    polyaTerm 0 u = 8 * Real.exp (u / 2) * polyaXVar u * polyaYVar u * Real.exp (-polyaXVar u) := by
  unfold polyaTerm polyaYVar polyaXVar
  dsimp only
  simp only [Nat.zero_add, Nat.cast_one, one_pow, mul_one]
  ring

theorem polyaKernelPhi_eq_term0_mul_one_add_R {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    0 < polyaTerm 0 u ∧ 0 < polyaRSeries 0 u ∧
    polyaKernelPhi u = polyaTerm 0 u * (1 + polyaRSeries 0 u) := by
  have ⟨hx_gt, hy_gt⟩ := polyaXVar_ge_five_halves hu
  have hT0 : polyaTerm 0 u = 8 * Real.exp (u / 2) * polyaXVar u * polyaYVar u * Real.exp (-polyaXVar u) :=
    polyaTerm_zero_eq u
  have hT0_pos : 0 < polyaTerm 0 u := by rw [hT0]; positivity
  have hratio : ∀ k : ℕ, polyaTerm (k + 1) u = polyaTerm 0 u * polyaRTerm 0 k u := fun k => by
    have hxy : polyaYVar u = polyaXVar u - 3 / 2 := rfl
    have hsplit : Real.exp (-(Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) =
        Real.exp (-polyaXVar u) * Real.exp (-(polyaAShift k * polyaXVar u)) := by
      rw [← Real.exp_add]; congr 1; unfold polyaXVar polyaAShift; ring
    have hy_ne : polyaYVar u ≠ 0 := by linarith
    dsimp only [polyaRTerm, polyaQTerm, polyaETerm, polyaQPoly, polyaEPoly]
    simp only [pow_zero, one_mul, zero_add, pow_one]
    rw [hT0]; unfold polyaTerm; dsimp only
    rw [show k + 1 + 1 = k + 2 by ring, hsplit]
    have hx_def : Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) =
        ((k + 2 : ℕ) : ℝ) ^ 2 * polyaXVar u := by unfold polyaXVar; ring
    rw [hx_def]
    have ha_def : polyaAShift k = ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := rfl
    rw [ha_def]; field_simp [hy_ne]; rw [hxy]; ring
  have hsumR := (polyaRSeries_summable_and_hasDerivAt hu).1 0
  have hR_pos : 0 < polyaRSeries 0 u := by
    have ht_pos : ∀ k : ℕ, 0 < polyaRTerm 0 k u := fun k => by
      have ha := (polyaAShift_ge k).1
      dsimp only [polyaRTerm, polyaQTerm, polyaETerm, polyaQPoly, polyaEPoly]
      simp only [pow_zero, one_mul, zero_add, pow_one]
      positivity
    unfold polyaRSeries
    exact (ht_pos 0).trans_le (hsumR.le_tsum 0 (fun k _ => (ht_pos k).le))
  have hsum_phi : Summable (fun m : ℕ => polyaTerm m u) :=
    (summable_nat_add_iff 1).mp ((hsumR.mul_left (polyaTerm 0 u)).congr fun k => (hratio k).symm)
  have hphi_eq : polyaKernelPhi u = polyaTerm 0 u * (1 + polyaRSeries 0 u) := by
    unfold polyaKernelPhi polyaRSeries
    rw [hsum_phi.tsum_eq_zero_add, mul_add, mul_one, ← tsum_mul_left]
    congr 1; exact tsum_congr hratio
  exact ⟨hT0_pos, hR_pos, hphi_eq⟩

/-- Exact 1st–4th derivative chain of `L(u) = log(polyaKernelPhi u)` on `u > -1/10`. -/
theorem hasDerivAt_log_polyaKernelPhi_chain {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    HasDerivAt (deriv (fun t => Real.log (polyaKernelPhi t)))
      (iteratedDeriv 2 (fun t => Real.log (polyaKernelPhi t)) u) u ∧
    HasDerivAt (iteratedDeriv 2 (fun t => Real.log (polyaKernelPhi t)))
      (iteratedDeriv 3 (fun t => Real.log (polyaKernelPhi t)) u) u ∧
    HasDerivAt (iteratedDeriv 3 (fun t => Real.log (polyaKernelPhi t)))
      (polyaL1Deriv4 u + polyaLog1RDeriv4 u) u := by
  let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
  let L1d1 : ℝ → ℝ := fun t => 9 / 2 + 3 / polyaYVar t - 2 * polyaXVar t
  let L1d2 : ℝ → ℝ := fun t => -6 * polyaXVar t / polyaYVar t ^ 2 - 4 * polyaXVar t
  let L1d3 : ℝ → ℝ := fun t => -8 * polyaXVar t + 12 * polyaXVar t * (polyaXVar t + 3 / 2) / polyaYVar t ^ 3
  let D1 : ℝ → ℝ := fun t => polyaRSeries 1 t / (1 + polyaRSeries 0 t)
  let D2 : ℝ → ℝ := fun t => (polyaRSeries 2 t * (1 + polyaRSeries 0 t) - polyaRSeries 1 t ^ 2) /
    (1 + polyaRSeries 0 t) ^ 2
  let D3 : ℝ → ℝ := fun t => polyaRSeries 3 t / (1 + polyaRSeries 0 t) -
    3 * polyaRSeries 2 t * polyaRSeries 1 t / (1 + polyaRSeries 0 t) ^ 2 +
    2 * polyaRSeries 1 t ^ 3 / (1 + polyaRSeries 0 t) ^ 3
  have hL_d1 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt L (L1d1 t + D1 t) t := fun t ht => by
    have ⟨hT0, hR0, _⟩ := polyaKernelPhi_eq_term0_mul_one_add_R ht
    have ⟨_, hR1, _, _, _⟩ := polyaRSeries_summable_and_hasDerivAt ht
    have hy_ne : polyaYVar t ≠ 0 := by linarith [(polyaXVar_ge_five_halves ht).2]
    have h1R_ne : 1 + polyaRSeries 0 t ≠ 0 := by linarith
    have heq : ∀ᶠ s in 𝓝 t, L s = Real.log (polyaTerm 0 s) + Real.log (1 + polyaRSeries 0 s) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have ⟨hT, hR, hphi⟩ := polyaKernelPhi_eq_term0_mul_one_add_R hs
      dsimp only [L]; rw [hphi, Real.log_mul hT.ne' (by linarith)]
    have hT0_eq : ∀ᶠ s in 𝓝 t,
        polyaTerm 0 s = 8 * Real.exp (s / 2) * polyaXVar s * polyaYVar s * Real.exp (-polyaXVar s) :=
      Filter.Eventually.of_forall polyaTerm_zero_eq
    have hlogT0 : HasDerivAt (fun s => Real.log (polyaTerm 0 s)) (L1d1 t) t := by
      have hx := hasDerivAt_polyaXVar t
      have hy := hasDerivAt_polyaYVar t
      have he1 : HasDerivAt (fun s => 8 * Real.exp (s / 2)) (4 * Real.exp (t / 2)) t := by
        have ht2 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
        refine (ht2.exp.const_mul 8).congr_deriv ?_; ring
      have hprod := (((he1.mul hx).mul hy).mul hx.neg.exp)
      have hlog := (hprod.congr_of_eventuallyEq hT0_eq).log hT0.ne'
      refine hlog.congr_deriv ?_
      rw [polyaTerm_zero_eq t]
      have hx_ne : polyaXVar t ≠ 0 := by linarith [(polyaXVar_ge_five_halves ht).1]
      have he_ne1 : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
      have he_ne2 : Real.exp (-polyaXVar t) ≠ 0 := (Real.exp_pos _).ne'
      dsimp only [L1d1]; simp only [Pi.mul_apply, Pi.neg_apply]
      field_simp [hx_ne, hy_ne, he_ne1, he_ne2]
      have hxy : polyaYVar t = polyaXVar t - 3 / 2 := rfl
      rw [hxy]; ring
    have hlogR : HasDerivAt (fun s => Real.log (1 + polyaRSeries 0 s)) (D1 t) t :=
      (hR1.const_add 1).log h1R_ne
    exact (hlogT0.add hlogR).congr_of_eventuallyEq heq
  have hL_d2 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt (deriv L) (L1d2 t + D2 t) t := fun t ht => by
    have ⟨_, hR0, _⟩ := polyaKernelPhi_eq_term0_mul_one_add_R ht
    have ⟨_, hR1, hR2, _, _⟩ := polyaRSeries_summable_and_hasDerivAt ht
    have hy_ne : polyaYVar t ≠ 0 := by linarith [(polyaXVar_ge_five_halves ht).2]
    have h1R_ne : 1 + polyaRSeries 0 t ≠ 0 := by linarith
    have heq : ∀ᶠ s in 𝓝 t, deriv L s = L1d1 s + D1 s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact (hL_d1 s hs).deriv
    have h1 : HasDerivAt L1d1 (L1d2 t) t := by
      have hx := hasDerivAt_polyaXVar t; have hy := hasDerivAt_polyaYVar t
      refine ((((hasDerivAt_const t (9 / 2 : ℝ)).add ((hasDerivAt_const t (3 : ℝ)).div hy hy_ne)).sub
        (hx.const_mul 2))).congr_deriv ?_
      dsimp only [L1d2]; field_simp [hy_ne]; ring
    have h2 : HasDerivAt D1 (D2 t) t := by
      refine (hR2.div (hR1.const_add 1) h1R_ne).congr_deriv ?_
      dsimp only [D2]; ring
    exact (h1.add h2).congr_of_eventuallyEq heq
  have hL_d3 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt (deriv (deriv L)) (L1d3 t + D3 t) t := fun t ht => by
    have ⟨_, hR0, _⟩ := polyaKernelPhi_eq_term0_mul_one_add_R ht
    have ⟨_, hR1, hR2, hR3, _⟩ := polyaRSeries_summable_and_hasDerivAt ht
    have hy_ne : polyaYVar t ≠ 0 := by linarith [(polyaXVar_ge_five_halves ht).2]
    have h1R_ne : 1 + polyaRSeries 0 t ≠ 0 := by linarith
    have heq : ∀ᶠ s in 𝓝 t, deriv (deriv L) s = L1d2 s + D2 s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact (hL_d2 s hs).deriv
    have h1 : HasDerivAt L1d2 (L1d3 t) t := by
      have hx := hasDerivAt_polyaXVar t; have hy := hasDerivAt_polyaYVar t
      refine (((hx.const_mul (-6)).div (hy.pow 2) (pow_ne_zero 2 hy_ne)).sub (hx.const_mul 4)).congr_deriv ?_
      dsimp only [L1d3]; simp only [Pi.pow_apply]
      field_simp [hy_ne]
      have hxy : polyaYVar t = polyaXVar t - 3 / 2 := rfl; rw [hxy]; ring
    have h2 : HasDerivAt D2 (D3 t) t := by
      have hnum := (hR3.mul (hR1.const_add 1)).sub (hR2.pow 2)
      refine (hnum.div ((hR1.const_add 1).pow 2) (pow_ne_zero 2 h1R_ne)).congr_deriv ?_
      dsimp only [D3]; simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp [h1R_ne]; ring
    exact (h1.add h2).congr_of_eventuallyEq heq
  have ⟨_, hR0, _⟩ := polyaKernelPhi_eq_term0_mul_one_add_R hu
  have ⟨_, hR1, hR2, hR3, hR4⟩ := polyaRSeries_summable_and_hasDerivAt hu
  have hy_ne : polyaYVar u ≠ 0 := by linarith [(polyaXVar_ge_five_halves hu).2]
  have h1R_ne : 1 + polyaRSeries 0 u ≠ 0 := by linarith
  have heq3 : ∀ᶠ s in 𝓝 u, iteratedDeriv 3 L s = L1d3 s + D3 s := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    exact (hL_d3 s hs).deriv
  have h1 : HasDerivAt L1d3 (polyaL1Deriv4 u) u := by
    have hx := hasDerivAt_polyaXVar u; have hy := hasDerivAt_polyaYVar u
    have hnum := (hx.const_mul 12).mul (hx.add_const (3 / 2 : ℝ))
    refine ((hx.const_mul (-8)).add (hnum.div (hy.pow 3) (pow_ne_zero 3 hy_ne))).congr_deriv ?_
    unfold polyaL1Deriv4; simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp [hy_ne]
    have hxy : polyaYVar u = polyaXVar u - 3 / 2 := rfl; rw [hxy]; ring
  have h2 : HasDerivAt D3 (polyaLog1RDeriv4 u) u := by
    have ht1 := hR4.div (hR1.const_add 1) h1R_ne
    have ht2 := ((hR3.const_mul 3).mul hR2).div ((hR1.const_add 1).pow 2) (pow_ne_zero 2 h1R_ne)
    have ht3 := ((hR2.pow 3).const_mul 2).div ((hR1.const_add 1).pow 3) (pow_ne_zero 3 h1R_ne)
    refine ((ht1.sub ht2).add ht3).congr_deriv ?_
    unfold polyaLog1RDeriv4; simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp [h1R_ne]; ring
  have hd2_eq : iteratedDeriv 2 L = deriv (deriv L) := by
    ext s; rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd2_u : HasDerivAt (deriv L) (iteratedDeriv 2 L u) u := by
    rw [hd2_eq, (hL_d2 u hu).deriv]; exact hL_d2 u hu
  have hd3_u : HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L u) u := by
    rw [hd2_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, (hL_d3 u hu).deriv]
    exact hL_d3 u hu
  exact ⟨hd2_u, hd3_u, (h1.add h2).congr_of_eventuallyEq heq3⟩

end

#print axioms polyaRSeries_summable_and_hasDerivAt
#print axioms polyaKernelPhi_eq_term0_mul_one_add_R
#print axioms hasDerivAt_log_polyaKernelPhi_chain

end ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
