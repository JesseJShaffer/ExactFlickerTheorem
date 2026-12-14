module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.Research.Matched2DThetaWaxmanBeyondOneBridge
public import RiemannHypothesis.Research.IntegralB4SquierConeAndLKBRelationBridge
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Matrix.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge

open Complex Matrix
open scoped BigOperators LaurentPolynomial
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.Research.Matched2DThetaWaxmanBeyondOneBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.IntegralB4SquierConeAndLKBRelationBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge (burauMat)

@[expose] public section

/-! # ERH Complex Trivial-Zero Crescent Exclusion, QAM, `Glog`, Stage-10 Guards & Integral `B_4`

Quarantined `ℝ`/`ℂ` Stage-10 companion bridge (`LAW-5` `< 480` lines) unifying:
1. `#085` Open Crescent Exclusion (`CTZ-1`, `CTZ-2`, `CTZ-3` / `RH-GUARD-08`, Real Trivial Zeros,
   and Master Exclusion Corollary `u085 s ∈ C_{#085} → 1/2 < Re(s) < 1`);
2. Additive-phase multiplicative QAM (`qamWeight`), `Glog` reciprocal Gamma recurrence
   (`R11-POS-RH2`), Rayleigh quotient scale invariance (`R11-GUARD-RH1`), and explicit `χ_{-4}`
   `tailBiasD` sign-flip witness (`R11-GUARD-RH3`);
3. Pure-discrete integral `B_4` Squier unitarity, `ZMod 5` vs. `ℤ[T;T⁻¹]` collapse guard
   (`R11-GUARD-BR1`), and `6 × 6` `LKB_4` braid relations (`R11-POS-BR2`) from
   `IntegralB4SquierConeAndLKBRelationBridge`. -/

-- ============================================================================
-- SECTION 1: ERH COMPLEX TRIVIAL-ZERO CRESCENT EXCLUSION (`CTZ-1`, `CTZ-2`, `CTZ-3`)
-- ============================================================================

/-- `#085` unit-disk Möbius coordinate `u(s) = 1 - 1 / s = mobiusUnitDiskU s`. -/
noncomputable def u085 (s : ℂ) : ℂ := 1 - 1 / s

/-- Open `#085` crescent `‖u‖ < 1 ∧ 1/2 < ‖u - 1/2‖`. -/
def inOpenCrescent085 (u : ℂ) : Prop :=
  ‖u‖ < 1 ∧ (1 / 2 : ℝ) < ‖u - (1 / 2 : ℂ)‖

private lemma normSq_u085_eq {s : ℂ} (hs : s ≠ 0) :
    Complex.normSq (u085 s) = Complex.normSq (mobiusUnitInversion s) ∧
    Complex.normSq (u085 s - (1 / 2 : ℂ)) = Complex.normSq (mobiusUnitInversion s + 1 / 2) := by
  have hu : u085 s = -mobiusUnitInversion s :=
    (@mobiusUnitDiskU_neg_and_absorber_eq s 0).1 hs
  have hsub : u085 s - (1 / 2 : ℂ) = -(mobiusUnitInversion s + 1 / 2) := by
    rw [hu]; ring
  exact ⟨by rw [hu, Complex.normSq_neg], by rw [hsub, Complex.normSq_neg]⟩

private lemma norm_lt_one_iff_normSq_lt_one (u : ℂ) : ‖u‖ < 1 ↔ Complex.normSq u < 1 := by
  rw [Complex.normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg u]

private lemma one_lt_norm_iff_one_lt_normSq (u : ℂ) : 1 < ‖u‖ ↔ 1 < Complex.normSq u := by
  rw [Complex.normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg u]

private lemma half_lt_norm_iff (z : ℂ) :
    (1 / 2 : ℝ) < ‖z‖ ↔ (1 / 4 : ℝ) < Complex.normSq z := by
  rw [Complex.normSq_eq_norm_sq]; constructor <;> intro h <;> nlinarith [norm_nonneg z]

/-- Exact equivalence between the `#085` open crescent and the open strip `1/2 < Re(s) < 1`. -/
theorem inOpenCrescent085_u085_iff {s : ℂ} (hs : s ≠ 0) :
    inOpenCrescent085 (u085 s) ↔ 1 / 2 < s.re ∧ s.re < 1 := by
  unfold inOpenCrescent085
  rw [norm_lt_one_iff_normSq_lt_one, half_lt_norm_iff,
    (normSq_u085_eq hs).1, (normSq_u085_eq hs).2,
    ← (mobiusUnitInversion_criticalLine_iff_unitCircle hs).2.1,
    ← (mobiusUnitInversion_criticalStrip_crescent hs).2]

/-- **Real Trivial Zeros & Closed Left Half-Plane (`Re(s) ≤ 0, s ≠ 0`):**
    Strictly outside the unit disk (`1 < ‖u085 s‖`) and excluded from `inOpenCrescent085`. -/
theorem u085_real_trivial_zero_exclusion {s : ℂ} (hs : s ≠ 0) (hre : s.re ≤ 0) :
    1 < ‖u085 s‖ ∧ ¬ inOpenCrescent085 (u085 s) := by
  have hdef := mobiusUnitInversion_kRoot_normSq_sub 1 hs
  simp only [Complex.ofReal_one, sub_self, sub_zero, one_pow, mul_one] at hdef
  have hns_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs
  have hgt : 1 < Complex.normSq (u085 s) := by
    rw [(normSq_u085_eq hs).1]
    have hpos : 0 < (1 - 2 * s.re) / Complex.normSq s := div_pos (by linarith) hns_pos
    linarith
  have hnorm : 1 < ‖u085 s‖ := (one_lt_norm_iff_one_lt_normSq (u085 s)).mpr hgt
  exact ⟨hnorm, fun hc => by linarith [hc.1]⟩

/-- Specialization of trivial-zero exclusion to negative integers `s = -(n + 1 : ℂ)`. -/
theorem u085_neg_nat_trivial_zero_exclusion (n : ℕ) :
    let s : ℂ := -((n + 1 : ℕ) : ℂ)
    s ≠ 0 ∧ 1 < ‖u085 s‖ ∧ ¬ inOpenCrescent085 (u085 s) := by
  intro s
  have hs : s ≠ 0 := by
    dsimp [s]; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hre : s.re ≤ 0 := by
    dsimp [s]; exact neg_nonpos.mpr (Nat.cast_nonneg _)
  exact ⟨hs, u085_real_trivial_zero_exclusion hs hre⟩

/-- **`CTZ-1` (Imaginary Axis `Re(s) = 0, Im(s) ≠ 0`):**
    Maps to `Re(u085 s) = 1`, `1 < ‖u085 s‖`, and `¬ inOpenCrescent085 (u085 s)`. -/
theorem ctz1_imaginary_axis_exclusion {s : ℂ} (hre : s.re = 0) (him : s.im ≠ 0) :
    (u085 s).re = 1 ∧ 1 < ‖u085 s‖ ∧ ¬ inOpenCrescent085 (u085 s) := by
  have hs : s ≠ 0 := fun h => him (by rw [h, Complex.zero_im])
  have hre_u : (u085 s).re = 1 := by
    unfold u085
    rw [Complex.sub_re, Complex.one_re, one_div, Complex.inv_re, hre, zero_div, sub_zero]
  have hex := u085_real_trivial_zero_exclusion hs (le_of_eq hre)
  exact ⟨hre_u, hex.1, hex.2⟩

/-- **`CTZ-2` (Off-Axis Left Half-Plane `Re(s) ≤ 0, Im(s) ≠ 0`):**
    Maps strictly outside the unit disk (`1 < ‖u085 s‖`) and out of `inOpenCrescent085`. -/
theorem ctz2_closed_left_halfplane_exclusion {s : ℂ} (hre : s.re ≤ 0) (him : s.im ≠ 0) :
    1 < ‖u085 s‖ ∧ ¬ inOpenCrescent085 (u085 s) := by
  have hs : s ≠ 0 := fun h => him (by rw [h, Complex.zero_im])
  exact u085_real_trivial_zero_exclusion hs hre

/-- **`CTZ-3` (`RH-GUARD-08` Boundary `Re(s) = 1, Im(s) ≠ 0`):**
    Lies inside `‖u‖ < 1` yet sits on the inner boundary circle `‖u - 1/2‖ = 1/2`, hence excluded. -/
theorem ctz3_re_one_line_exclusion {s : ℂ} (hre : s.re = 1) (him : s.im ≠ 0) :
    ‖u085 s‖ < 1 ∧ ‖u085 s - (1 / 2 : ℂ)‖ = 1 / 2 ∧ ¬ inOpenCrescent085 (u085 s) := by
  have hs : s ≠ 0 := fun h => him (by rw [h, Complex.zero_im])
  have hlt : ‖u085 s‖ < 1 := by
    rw [norm_lt_one_iff_normSq_lt_one, (normSq_u085_eq hs).1]
    exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs).2.1.mp (by linarith)
  have hdef := mobiusUnitInversion_kRoot_normSq_sub (1 / 2 : ℝ) hs
  have hns_half : Complex.normSq (u085 s - (1 / 2 : ℂ)) = 1 / 4 := by
    rw [(normSq_u085_eq hs).2]
    have heq : mobiusUnitInversion s + 1 / 2 =
        mobiusUnitInversion s - (((1 / 2 : ℝ) : ℂ) - 1) := by
      push_cast; ring
    rw [heq]; rw [hre] at hdef
    have h0 : (1 - 2 * (1 / 2 : ℝ) * 1) / Complex.normSq s = 0 := by ring
    rw [h0] at hdef
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  have hnorm_half : ‖u085 s - (1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [Complex.normSq_eq_norm_sq] at hns_half
    nlinarith [norm_nonneg (u085 s - (1 / 2 : ℂ))]
  exact ⟨hlt, hnorm_half, fun hc => by linarith [hc.2]⟩

/-- **Master `#085` Crescent Exclusion Corollary:**
    Every `s ≠ 0` mapped into `inOpenCrescent085` lies strictly in the right half-strip `1/2 < Re(s) < 1`. -/
theorem erh_crescent_master_exclusion {s : ℂ} (hs : s ≠ 0)
    (hc : inOpenCrescent085 (u085 s)) :
    1 / 2 < s.re ∧ s.re < 1 :=
  (inOpenCrescent085_u085_iff hs).mp hc

-- ============================================================================
-- SECTION 2: MULTIPLICATIVE QAM, `Glog`, `R11-GUARD-RH1` & `R11-GUARD-RH3`
-- ============================================================================

/-- Additive-phase QAM weight `z(n) = R(n) * exp(i * Θ(n))`. -/
noncomputable def qamWeight (R Θ : ℕ → ℝ) (n : ℕ) : ℂ :=
  (R n : ℂ) * Complex.exp (Complex.I * (Θ n : ℂ))

/-- Complete multiplicativity of additive-phase QAM weights (valid on prime powers too). -/
theorem qamWeight_mul {R Θ : ℕ → ℝ}
    (hR : ∀ m n : ℕ, R (m * n) = R m * R n)
    (hΘ : ∀ m n : ℕ, Θ (m * n) = Θ m + Θ n) :
    ∀ m n : ℕ, qamWeight R Θ (m * n) = qamWeight R Θ m * qamWeight R Θ n := by
  intro m n
  unfold qamWeight
  rw [hR, hΘ]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

theorem qamWeight_pow {R Θ : ℕ → ℝ} (hR1 : R 1 = 1) (hΘ1 : Θ 1 = 0)
    (hR : ∀ m n : ℕ, R (m * n) = R m * R n)
    (hΘ : ∀ m n : ℕ, Θ (m * n) = Θ m + Θ n) :
    ∀ n k : ℕ, qamWeight R Θ (n ^ k) = (qamWeight R Θ n) ^ k := by
  intro n k
  induction k with
  | zero =>
    unfold qamWeight
    rw [pow_zero, pow_zero, hR1, hΘ1]
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, qamWeight_mul hR hΘ, ih]

/-- Reciprocal Gamma log-shift `Glog(1 + w) = Γ(1 + w)⁻¹ - 1` (`R11-POS-RH2`). -/
noncomputable def glogRecip (w : ℂ) : ℂ :=
  (Complex.Gamma (1 + w))⁻¹ - 1

/-- Exact functional recurrence `(1 + Glog(1 + (w + 1))) * (1 + w) = 1 + Glog(1 + w)`
    derived purely from `Complex.Gamma (1 + w) ≠ 0` (using `Complex.Gamma_zero`). -/
theorem glogRecip_recurrence {w : ℂ} (hG : Complex.Gamma (1 + w) ≠ 0) :
    (1 + glogRecip (w + 1)) * (1 + w) = 1 + glogRecip w := by
  have hw : 1 + w ≠ 0 := fun h => hG (by rw [h, Complex.Gamma_zero])
  unfold glogRecip
  have hadd : Complex.Gamma (1 + (w + 1)) = (1 + w) * Complex.Gamma (1 + w) := by
    rw [show (1 : ℂ) + (w + 1) = (1 + w) + 1 by ring, Complex.Gamma_add_one (1 + w) hw]
  rw [add_sub_cancel, add_sub_cancel, hadd, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hw, mul_one]

theorem glogRecip_nat (N : ℕ) :
    1 + glogRecip (N : ℂ) = ((N.factorial : ℂ))⁻¹ := by
  unfold glogRecip
  rw [add_sub_cancel, add_comm (1 : ℂ) (N : ℂ), Complex.Gamma_nat_eq_factorial]

/-- **`R11-GUARD-RH1` (Bilinear Rayleigh Quotient Scale Invariance over any Field `K`):**
    Uniform scaling `v ↦ c • v` (`c ≠ 0`) inflates `‖c • v‖²` and `(c • v) ⬝ᵥ G *ᵥ (c • v)`
    while leaving the normalized Rayleigh quotient identically invariant. -/
theorem rayleighQuotient_scale_invariant {K : Type*} [Field K] {M : ℕ}
    (G : Matrix (Fin M) (Fin M) K) {c : K} (hc : c ≠ 0) {v : Fin M → K} (hv : v ⬝ᵥ v ≠ 0) :
    ((c • v) ⬝ᵥ (G *ᵥ (c • v))) / ((c • v) ⬝ᵥ (c • v)) =
      (v ⬝ᵥ (G *ᵥ v)) / (v ⬝ᵥ v) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp [hc, hv]

/-- **`R11-GUARD-RH1` (Hermitian Rayleigh Quotient Scale Invariance over `ℂ`):** -/
theorem hermitianRayleigh_scale_invariant {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) {c : ℂ} (hc : c ≠ 0) {v : Fin M → ℂ}
    (hv : (star v) ⬝ᵥ v ≠ 0) :
    ((star (c • v)) ⬝ᵥ (G *ᵥ (c • v))) / ((star (c • v)) ⬝ᵥ (c • v)) =
      ((star v) ⬝ᵥ (G *ᵥ v)) / ((star v) ⬝ᵥ v) := by
  have hstar : star (c • v) = (star c) • star v := by
    ext i
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, mul_comm]
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  rw [hstar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp [hsc, hc, hv]

/-- Character-weighted partial `tailBiasD` functional `L * P^2 - L⁻¹` (`Eq. (7)`). -/
noncomputable def eulerTailBias (L P : ℝ) : ℝ :=
  L * P ^ 2 - L⁻¹

/-- Exact algebraic Euler-descent step for `eulerTailBias`. -/
theorem eulerTailBias_descent (L P c : ℝ) :
    eulerTailBias L (P * (1 - c)) - eulerTailBias L P =
      (eulerTailBias L P + L⁻¹) * ((1 - c) ^ 2 - 1) := by
  unfold eulerTailBias
  ring

/-- Cross-wiring between `L4a`'s `GaussRat` Squier `H_3` determinant cone and `M9`'s complex
    `squierComplexPoint` cone (`squier_cone_sHat_complex_bridge`). -/
theorem squierComplexPoint_cone_compat (a b : ℤ) (hab : a ^ 2 < b ^ 2) :
    0 < (SquierPsi1BurauLocalEulerFactorBridge.squierH3
      (ImaginaryFiveUPDualProcessionBridge.squierSplitS ⟨b, a⟩)).det.re ↔
      ((squierComplexPoint a b ^ 2).re) ^ 2 > ((squierComplexPoint a b ^ 2).im) ^ 2 := by
  have h1 := squierCone_gaussRat_separation_and_sHat_bridge.2.2.1 a b hab
  have h2 := (squier_cone_sHat_complex_bridge.1 a b).2.2.2.2.2.1
  have h3 := (squier_cone_sHat_complex_bridge.1 a b).2.2.2.2.2.2.1
  exact h1.trans (h2.trans h3.symm)

/-- **`R11-GUARD-RH3` (Explicit `χ_{-4}` Consecutive-Prime Sign-Flip Witness at `s = 2`):**
    For every real `L ∈ (0.915, 0.9165)` (covering `L(2, χ_{-4}) ≈ 0.91596559`), the exact
    `χ_{-4}` partial Euler-tail bias flips sign across consecutive prime stages `3 → 5 → 11 → 13`
    (`+ → - → + → -`), proving sign-locking is not zero-free equivalence. -/
theorem eulerTailBias_chi4_sign_flips {L : ℝ} (hlo : 915 / 1000 < L) (hhi : L < 9165 / 10000) :
    let e3 : ℝ := 1 - (-1 : ℝ) / 3 ^ 2
    let e5 : ℝ := e3 * (1 - (1 : ℝ) / 5 ^ 2)
    let e7 : ℝ := e5 * (1 - (-1 : ℝ) / 7 ^ 2)
    let e11 : ℝ := e7 * (1 - (-1 : ℝ) / 11 ^ 2)
    let e13 : ℝ := e11 * (1 - (1 : ℝ) / 13 ^ 2)
    0 < eulerTailBias L e3 ∧
    eulerTailBias L e5 < 0 ∧
    0 < eulerTailBias L e11 ∧
    eulerTailBias L e13 < 0 := by
  intro e3 e5 e7 e11 e13
  have he3 : e3 = 10 / 9 := by dsimp [e3]; norm_num
  have he5 : e5 = 16 / 15 := by dsimp [e5]; rw [he3]; norm_num
  have he11 : e11 = 19520 / 17787 := by dsimp [e11, e7]; rw [he5]; norm_num
  have he13 : e13 = 156160 / 143143 := by dsimp [e13]; rw [he11]; norm_num
  have hL_pos : 0 < L := by linarith
  have hL_inv : L * L⁻¹ = 1 := mul_inv_cancel₀ hL_pos.ne'
  have hpos_of : ∀ P : ℝ, 0 < L * P - 1 → 0 < L * P + 1 → 0 < eulerTailBias L P := by
    intro P hp1 hp2
    unfold eulerTailBias
    have hmul : L * (L * P ^ 2 - L⁻¹) = (L * P - 1) * (L * P + 1) := by
      rw [mul_sub, hL_inv]; ring
    have hprod : 0 < L * (L * P ^ 2 - L⁻¹) := by rw [hmul]; exact mul_pos hp1 hp2
    nlinarith
  have hneg_of : ∀ P : ℝ, L * P - 1 < 0 → 0 < L * P + 1 → eulerTailBias L P < 0 := by
    intro P hn1 hp2
    unfold eulerTailBias
    have hmul : L * (L * P ^ 2 - L⁻¹) = (L * P - 1) * (L * P + 1) := by
      rw [mul_sub, hL_inv]; ring
    have hprod : L * (L * P ^ 2 - L⁻¹) < 0 := by rw [hmul]; exact mul_neg_of_neg_of_pos hn1 hp2
    nlinarith
  exact ⟨hpos_of e3 (by rw [he3]; linarith) (by rw [he3]; linarith),
    hneg_of e5 (by rw [he5]; linarith) (by rw [he5]; linarith),
    hpos_of e11 (by rw [he11]; linarith) (by rw [he11]; linarith),
    hneg_of e13 (by rw [he13]; linarith) (by rw [he13]; linarith)⟩

-- ============================================================================
-- SECTION 3: STAGE-10 COMPANION SUMMARY THEOREM (`L4b`)
-- ============================================================================

/-- **Stage-10 Companion Summary Theorem (`ERHComplexTrivialZerosQAMAndIntegralB4Bridge`):**
    Unifies `#085` complex trivial-zero crescent exclusion (`CTZ-1/2/3`), additive-phase QAM
    multiplicativity, `Glog` recurrence, `R11-GUARD-RH1` Rayleigh scale invariance,
    `R11-GUARD-RH3` `χ_{-4}` Euler-tail sign flips, and `IntegralB4SquierConeAndLKBRelationBridge`
    (`B_3`/`B_4` Squier unitarity, `ZMod 5` vs. `ℤ[T;T⁻¹]` collapse guard, and `LKB_4` braid laws). -/
theorem erh_unconditional_core_summary :
    ((∀ {s : ℂ}, s ≠ 0 → s.re ≤ 0 → 1 < ‖u085 s‖ ∧ ¬ inOpenCrescent085 (u085 s)) ∧
     (∀ {s : ℂ}, s.re = 0 → s.im ≠ 0 → (u085 s).re = 1 ∧ 1 < ‖u085 s‖ ∧ ¬ inOpenCrescent085 (u085 s)) ∧
     (∀ {s : ℂ}, s.re ≤ 0 → s.im ≠ 0 → 1 < ‖u085 s‖ ∧ ¬ inOpenCrescent085 (u085 s)) ∧
     (∀ {s : ℂ}, s.re = 1 → s.im ≠ 0 → ‖u085 s‖ < 1 ∧ ‖u085 s - (1 / 2 : ℂ)‖ = 1 / 2 ∧ ¬ inOpenCrescent085 (u085 s)) ∧
     (∀ {s : ℂ}, s ≠ 0 → inOpenCrescent085 (u085 s) → 1 / 2 < s.re ∧ s.re < 1)) ∧
    ((∀ {R Θ : ℕ → ℝ}, (∀ m n, R (m * n) = R m * R n) → (∀ m n, Θ (m * n) = Θ m + Θ n) →
       ∀ m n, qamWeight R Θ (m * n) = qamWeight R Θ m * qamWeight R Θ n) ∧
     (∀ {w : ℂ}, Complex.Gamma (1 + w) ≠ 0 → (1 + glogRecip (w + 1)) * (1 + w) = 1 + glogRecip w) ∧
     (∀ N : ℕ, 1 + glogRecip (N : ℂ) = ((N.factorial : ℂ))⁻¹) ∧
     (∀ {M : ℕ} (G : Matrix (Fin M) (Fin M) ℂ) {c : ℂ}, c ≠ 0 → ∀ {v : Fin M → ℂ}, (star v) ⬝ᵥ v ≠ 0 →
       ((star (c • v)) ⬝ᵥ (G *ᵥ (c • v))) / ((star (c • v)) ⬝ᵥ (c • v)) =
         ((star v) ⬝ᵥ (G *ᵥ v)) / ((star v) ⬝ᵥ v)) ∧
     (∀ {L : ℝ}, 915 / 1000 < L → L < 9165 / 10000 →
       0 < eulerTailBias L (1 - (-1 : ℝ) / 3 ^ 2) ∧
       eulerTailBias L ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2)) < 0 ∧
       0 < eulerTailBias L ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2) * (1 - (-1 : ℝ) / 7 ^ 2) * (1 - (-1 : ℝ) / 11 ^ 2)) ∧
       eulerTailBias L ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2) * (1 - (-1 : ℝ) / 7 ^ 2) * (1 - (-1 : ℝ) / 11 ^ 2) * (1 - (1 : ℝ) / 13 ^ 2)) < 0)) ∧
    ((∀ {R : Type*} [CommRing R] (bar : R →+* R) {s s_inv : R},
       s * s_inv = 1 → bar s = s_inv →
       (∀ j : Fin 2, burauMat 2 j (s ^ 2) * squierH2R bar s * matDagR bar (burauMat 2 j (s ^ 2)) = squierH2R bar s) ∧
       (∀ j : Fin 3, burauMat 3 j (s ^ 2) * squierH3R bar s * matDagR bar (burauMat 3 j (s ^ 2)) = squierH3R bar s)) ∧
     ((burauMat 3 0 (-1 : ZMod 5) * burauMat 3 1 (-1 : ZMod 5)) ^ 6 = 1 ∧
      (∀ t₀ : (ZMod 5)ˣ, (burauMat 3 0 (t₀ : ZMod 5) * burauMat 3 1 (t₀ : ZMod 5)) ^ 12 = 1) ∧
      (burauMat 3 0 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * burauMat 3 1 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹])) ^ 6 ≠ 1 ∧
      (burauMat 3 0 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * burauMat 3 1 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹])) ^ 12 ≠ 1) ∧
     (∀ {R : Type*} [CommRing R] {q q_inv t t_inv : R},
       q * q_inv = 1 → t * t_inv = 1 →
       (∀ k : Fin 3, lkb4Gen k q t * lkb4Inv k q q_inv t t_inv = 1 ∧ lkb4Inv k q q_inv t t_inv * lkb4Gen k q t = 1) ∧
       lkb4Gen 0 q t * lkb4Gen 1 q t * lkb4Gen 0 q t = lkb4Gen 1 q t * lkb4Gen 0 q t * lkb4Gen 1 q t ∧
       lkb4Gen 1 q t * lkb4Gen 2 q t * lkb4Gen 1 q t = lkb4Gen 2 q t * lkb4Gen 1 q t * lkb4Gen 2 q t ∧
       lkb4Gen 0 q t * lkb4Gen 2 q t = lkb4Gen 2 q t * lkb4Gen 0 q t)) :=
  ⟨⟨fun hs hre => u085_real_trivial_zero_exclusion hs hre,
    fun hre him => ctz1_imaginary_axis_exclusion hre him,
    fun hre him => ctz2_closed_left_halfplane_exclusion hre him,
    fun hre him => ctz3_re_one_line_exclusion hre him,
    fun hs hc => erh_crescent_master_exclusion hs hc⟩,
   ⟨fun hR hΘ => qamWeight_mul hR hΘ,
    fun hG => glogRecip_recurrence hG,
    glogRecip_nat,
    fun {_} G {_} hc {_} hv => hermitianRayleigh_scale_invariant G hc hv,
    fun hlo hhi => eulerTailBias_chi4_sign_flips hlo hhi⟩,
   ⟨fun {_} _ bar {_ _} hs hbar_s =>
      ⟨squierH2R_burau_unitary bar hs hbar_s, squierH3R_burau_unitary bar hs hbar_s⟩,
    ⟨burau3_zmod5_collapse_vs_laurent_noncollapse.1,
     burau3_zmod5_collapse_vs_laurent_noncollapse.2.1,
     burau3_zmod5_collapse_vs_laurent_noncollapse.2.2.1,
     burau3_zmod5_collapse_vs_laurent_noncollapse.2.2.2⟩,
    fun {_} _ {_ _ _ _} hq ht =>
      ⟨lkb4_inverse_laws hq ht,
       (lkb4_braid_relations _ _).1,
       (lkb4_braid_relations _ _).2.1,
       (lkb4_braid_relations _ _).2.2⟩⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
