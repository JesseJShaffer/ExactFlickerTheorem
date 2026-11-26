module

public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
public import RiemannHypothesis.Research.PolyaLogDeriv4Decomposition

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge

@[expose] public section

-- ============================================================================
-- SECTION 1: GENERIC REAL PRIMITIVE CHARACTER KERNEL DECOMPOSITION
-- ============================================================================

/-- Exponential scaling variable `x_D(u) = (π / D) * exp(2u)` for conductor `D ≥ 2`. -/
noncomputable def charXVar (D : ℕ) (u : ℝ) : ℝ := (Real.pi / (D : ℝ)) * Real.exp (2 * u)

/-- Parity exponent `α_ε`: `1/2` for even characters, `3/2` for odd characters. -/
noncomputable def charAlpha (ε : CharParity) : ℝ :=
  match ε with | .even0 => (1 / 2 : ℝ) | .odd1 => (3 / 2 : ℝ)

/-- Parity weight `w_ε(n)`: `1` for even characters, `n` for odd characters. -/
noncomputable def charWeight (ε : CharParity) (n : ℕ) : ℝ :=
  match ε with | .even0 => 1 | .odd1 => (n : ℝ)

/-- Leading `n = 1` profile `T_0(D, ε, u) = 4 * exp(α_ε u) * exp(-x_D(u))`. -/
noncomputable def charT0 (D : ℕ) (ε : CharParity) (u : ℝ) : ℝ :=
  4 * Real.exp (charAlpha ε * u) * Real.exp (-(charXVar D u))

/-- Exponent shift `a_k = (k + 2)^2 - 1` for term index `n = k + 2 ≥ 2`. -/
noncomputable def charAShift (k : ℕ) : ℝ := ((k + 2 : ℕ) : ℝ) ^ 2 - 1

/-- `j`-th `u`-derivative of the `k`-th perturbation term (`n = k + 2 ≥ 2`) in `R_{D, χZ, ε}(u)`. -/
noncomputable def charRTerm (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (j k : ℕ) (u : ℝ) : ℝ :=
  (χZ ((k + 2 : ℕ) : ℤ) : ℝ) * charWeight ε (k + 2) * (-1 : ℝ) ^ j *
    polyaEPoly j (charAShift k * charXVar D u) * Real.exp (-(charAShift k * charXVar D u))

/-- Perturbation series `R^{(j)}_{D, χZ, ε}(u) = ∑' k, charRTerm D χZ ε j k u`. -/
noncomputable def charRSeries (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (j : ℕ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, charRTerm D χZ ε j k u

/-- Exact first derivative `Φ'_{D, χZ, ε}(u)`. -/
noncomputable def charPhiDeriv (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (u : ℝ) : ℝ :=
  charT0 D ε u * ((charAlpha ε - 2 * charXVar D u) * (1 + charRSeries D χZ ε 0 u) +
    charRSeries D χZ ε 1 u)

/-- Exact 4th derivative `(log(1 + R))''''(u)` for any real primitive character kernel. -/
noncomputable def charLog1RDeriv4 (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (u : ℝ) : ℝ :=
  let R := charRSeries D χZ ε 0 u; let R1 := charRSeries D χZ ε 1 u; let R2 := charRSeries D χZ ε 2 u
  let R3 := charRSeries D χZ ε 3 u; let R4 := charRSeries D χZ ε 4 u
  R4 / (1 + R) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R) ^ 2 +
    12 * R2 * R1 ^ 2 / (1 + R) ^ 3 - 6 * R1 ^ 4 / (1 + R) ^ 4

/-- Reusable sharp `exp` lower bound `7.38 ≤ exp 2` via degree-7 Taylor series. -/
theorem exp_two_ge_738 : (738 / 100 : ℝ) ≤ Real.exp 2 := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hs
  norm_num at hs; linarith

/-- Reusable monotonicity lemma: `z ↦ z^d * exp(-z)` is antitone on `[d, ∞)`. -/
theorem pow_mul_exp_neg_antitone (d : ℕ) {a z : ℝ} (hda : (d : ℝ) ≤ a) (haz : a ≤ z) :
    z ^ d * Real.exp (-z) ≤ a ^ d * Real.exp (-a) := by
  cases d with
  | zero => simp only [pow_zero, one_mul]; exact Real.exp_le_exp.mpr (by linarith)
  | succ m =>
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ (m + 1) * Real.exp (-t))
        ((((m + 1 : ℕ) : ℝ) - x) * x ^ m * Real.exp (-x)) x := fun x => by
      have h1 := (hasDerivAt_pow (m + 1) x).mul (hasDerivAt_neg x).exp
      refine h1.congr_deriv ?_; simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]; ring
    have hanti : AntitoneOn (fun t : ℝ => t ^ (m + 1) * Real.exp (-t)) (Set.Ici a) :=
      antitoneOn_of_deriv_nonpos (convex_Ici a)
        (continuousOn_of_forall_continuousAt fun x _ => (hderiv x).continuousAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hxa : a ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          rw [(hderiv x).deriv]
          have hx0 : 0 ≤ x := le_trans (le_trans (Nat.cast_nonneg (m + 1)) hda) hxa
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hx0 _)) (Real.exp_pos _).le)
    exact hanti le_rfl haz haz

theorem charAShift_props (k : ℕ) :
    3 ≤ charAShift k ∧ 3 + 4 * (k : ℝ) ≤ charAShift k ∧ ((k + 2 : ℕ) : ℝ) ≤ charAShift k := by
  unfold charAShift
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Evenness of `charPolyaKernel D χZ ε` for any real primitive character with `rootNumber = 1`. -/
theorem charPolyaKernel_even {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    {ε : CharParity} (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (hpar : (ε = .even0 ∧ χ.Even) ∨ (ε = .odd1 ∧ χ.Odd)) (u : ℝ) :
    charPolyaKernel D χZ ε (-u) = charPolyaKernel D χZ ε u := by
  have hfeC := (complexParityThetaKernel_feq_and_rootNumber_norm hprim).1 (t := Real.exp (2 * u)) (Real.exp_pos _)
  rw [hroot, one_mul, hinv] at hfeC
  have hth_eq : ∀ t : ℝ, 0 < t → complexParityThetaKernel D χ t = (realParityTheta D χZ ε t : ℂ) := fun t ht => by
    have hbr := (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).1 ht
    rcases hpar with ⟨rfl, hev⟩ | ⟨rfl, hodd⟩
    · simp only [hev, ↓reduceIte] at hbr
      rw [← hbr]; unfold complexParityThetaKernel parityThetaKernel
      simp only [hev, ↓reduceIte]; exact tsum_congr fun n => by rw [← hlift.1 n]
    · simp only [hodd.not_even, ↓reduceIte] at hbr
      rw [← hbr]; unfold complexParityThetaKernel parityThetaKernel
      simp only [hodd.not_even, ↓reduceIte]; exact tsum_congr fun n => by rw [← hlift.1 n]
  have hexp_inv : 1 / Real.exp (2 * u) = Real.exp (2 * (-u)) := by
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  rw [hexp_inv, hth_eq (Real.exp (2 * (-u))) (Real.exp_pos _), hth_eq (Real.exp (2 * u)) (Real.exp_pos _)] at hfeC
  rcases hpar with ⟨rfl, hev⟩ | ⟨rfl, hodd⟩
  · simp only [hev, ↓reduceIte] at hfeC
    have hre := congrArg Complex.re hfeC
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    rw [← Real.exp_mul, show 2 * u * (1 / 2 : ℝ) = u by ring] at hre
    unfold charPolyaKernel; dsimp only; rw [hre]
    have he : Real.exp u * Real.exp ((1 / 2 : ℝ) * -u) = Real.exp ((1 / 2 : ℝ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination 2 * realParityTheta D χZ .even0 (Real.exp (2 * u)) * he
  · simp only [hodd.not_even, ↓reduceIte] at hfeC
    have hre := congrArg Complex.re hfeC
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    rw [← Real.exp_mul, show 2 * u * (3 / 2 : ℝ) = 3 * u by ring] at hre
    unfold charPolyaKernel; dsimp only; rw [hre]
    have he : Real.exp (3 * u) * Real.exp ((3 / 2 : ℝ) * -u) = Real.exp ((3 / 2 : ℝ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination 2 * realParityTheta D χZ .odd1 (Real.exp (2 * u)) * he

/-- Exact factorization `charPolyaKernel D χZ ε u = charT0 D ε u * (1 + charRSeries D χZ ε 0 u)`
    for EVERY real character lift with `χZ 1 = 1` (both even and odd!). -/
theorem charPolyaKernel_eq_T0_mul_one_add_R {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D}
    {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (hχ1 : χZ 1 = 1) (ε : CharParity) (u : ℝ) :
    charPolyaKernel D χZ ε u = charT0 D ε u * (1 + charRSeries D χZ ε 0 u) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  have hsum_all : Summable (fun n : ℕ =>
      (χZ ((n + 1 : ℕ) : ℤ) : ℝ) * charWeight ε (n + 1) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ))) := by
    have hbase := summable_nat_pow_exp_neg_sq (c := Real.pi * Real.exp (2 * u) / (D : ℝ)) (by positivity) 1
    refine Summable.of_norm_bounded hbase fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), pow_one,
      show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ) =
        -(Real.pi * Real.exp (2 * u) / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
    have hχ_le : |(χZ ((n + 1 : ℕ) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast habs ((n + 1 : ℕ) : ℤ)
    have hw_le : |charWeight ε (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) := by
      cases ε
      · unfold charWeight; rw [abs_one]; exact_mod_cast (show 1 ≤ n + 1 by linarith)
      · unfold charWeight; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hprod : |(χZ ((n + 1 : ℕ) : ℤ) : ℝ)| * |charWeight ε (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) :=
      (mul_le_mul hχ_le hw_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
  have hreal_eq : realParityTheta D χZ ε (Real.exp (2 * u)) =
      2 * ∑' n : ℕ, (χZ ((n + 1 : ℕ) : ℤ) : ℝ) * charWeight ε (n + 1) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ)) := by
    unfold realParityTheta charWeight
    cases ε
    · simp only [mul_one]
    · rfl
  have hterm0 : 2 * (2 * ((χZ ((0 + 1 : ℕ) : ℤ) : ℝ) * charWeight ε (0 + 1) *
      Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ)))) *
      Real.exp (charAlpha ε * u) = charT0 D ε u := by
    unfold charT0 charXVar
    have hw1 : charWeight ε 1 = 1 := by cases ε <;> simp [charWeight]
    simp only [zero_add, hw1, Nat.cast_one, hχ1, Int.cast_one, mul_one, one_pow, one_mul]
    rw [show -Real.pi * Real.exp (2 * u) / (D : ℝ) = -(Real.pi / (D : ℝ) * Real.exp (2 * u)) by ring]; ring
  have hshift : ∀ k : ℕ, 4 * Real.exp (charAlpha ε * u) *
      ((χZ ((k + 1 + 1 : ℕ) : ℤ) : ℝ) * charWeight ε (k + 1 + 1) *
        Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ))) =
      charT0 D ε u * charRTerm D χZ ε 0 k u := fun k => by
    unfold charT0 charRTerm charAShift charXVar; simp only [polyaEPoly, pow_zero, mul_one]
    rw [show k + 1 + 1 = k + 2 by ring]
    rw [show Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ)) =
        Real.exp (-(Real.pi / (D : ℝ) * Real.exp (2 * u))) *
          Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi / (D : ℝ) * Real.exp (2 * u)))) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  have hkern_eq : charPolyaKernel D χZ ε u =
      2 * realParityTheta D χZ ε (Real.exp (2 * u)) * Real.exp (charAlpha ε * u) := by
    cases ε <;> rfl
  rw [hkern_eq, hreal_eq, hsum_all.tsum_eq_zero_add]
  unfold charRSeries
  have hleft : 2 * (2 * ((χZ ((0 + 1 : ℕ) : ℤ) : ℝ) * charWeight ε (0 + 1) *
        Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ)) +
        ∑' k : ℕ, (χZ ((k + 1 + 1 : ℕ) : ℤ) : ℝ) * charWeight ε (k + 1 + 1) *
          Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ)))) *
        Real.exp (charAlpha ε * u) =
      charT0 D ε u + ∑' k : ℕ, 4 * Real.exp (charAlpha ε * u) *
        ((χZ ((k + 1 + 1 : ℕ) : ℤ) : ℝ) * charWeight ε (k + 1 + 1) *
          Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / (D : ℝ))) := by
    rw [tsum_mul_left]; linear_combination hterm0
  rw [hleft, mul_add, mul_one, ← tsum_mul_left]; congr 1; exact tsum_congr hshift

-- ============================================================================
-- SECTION 2: GENERIC `C⁴` LOG-DERIVATIVE CHAIN & ZERO-DERIVATIVES AT `u = 0`
-- ============================================================================

private theorem hasDerivAt_charXVar (D : ℕ) (u : ℝ) :
    HasDerivAt (charXVar D) (2 * charXVar D u) u := by
  unfold charXVar
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  refine (h2.exp.const_mul (Real.pi / (D : ℝ))).congr_deriv ?_; ring

private theorem hasDerivAt_charRTerm {D : ℕ} (hD2 : 2 ≤ D) (χZ : ℤ → ℤ) (ε : CharParity) (k : ℕ) (u : ℝ) :
    HasDerivAt (charRTerm D χZ ε 0 k) (charRTerm D χZ ε 1 k u) u ∧
    HasDerivAt (charRTerm D χZ ε 1 k) (charRTerm D χZ ε 2 k u) u ∧
    HasDerivAt (charRTerm D χZ ε 2 k) (charRTerm D χZ ε 3 k u) u ∧
    HasDerivAt (charRTerm D χZ ε 3 k) (charRTerm D χZ ε 4 k u) u := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hz_pos : 0 < charAShift k * charXVar D u := by
    unfold charXVar; have ha : 0 < charAShift k := by linarith [(charAShift_props k).1]
    positivity
  have step : ∀ (j : ℕ) (hstep : ∀ z : ℝ, z ≠ 0 → HasDerivAt (fun t => polyaEPoly j t * Real.exp (-t))
      ((-(polyaEPoly (j + 1) z) / (2 * z)) * Real.exp (-z)) z),
      HasDerivAt (charRTerm D χZ ε j k) (charRTerm D χZ ε (j + 1) k u) u := fun j hstep => by
    have hz : HasDerivAt (fun t => charAShift k * charXVar D t) (2 * (charAShift k * charXVar D u)) u :=
      ((hasDerivAt_charXVar D u).const_mul (charAShift k)).congr_deriv (by ring)
    have hcomp := (hstep (charAShift k * charXVar D u) hz_pos.ne').comp u hz
    have hmul : HasDerivAt (fun t => ((χZ ((k + 2 : ℕ) : ℤ) : ℝ) * charWeight ε (k + 2) * (-1 : ℝ) ^ j) *
        (polyaEPoly j (charAShift k * charXVar D t) * Real.exp (-(charAShift k * charXVar D t))))
        (((χZ ((k + 2 : ℕ) : ℤ) : ℝ) * charWeight ε (k + 2) * (-1 : ℝ) ^ j) *
          ((-(polyaEPoly (j + 1) (charAShift k * charXVar D u)) / (2 * (charAShift k * charXVar D u))) *
            Real.exp (-(charAShift k * charXVar D u)) * (2 * (charAShift k * charXVar D u)))) u := by
      simpa [Function.comp_def] using hcomp.const_mul ((χZ ((k + 2 : ℕ) : ℤ) : ℝ) * charWeight ε (k + 2) * (-1 : ℝ) ^ j)
    have hfun : (fun t => ((χZ ((k + 2 : ℕ) : ℤ) : ℝ) * charWeight ε (k + 2) * (-1 : ℝ) ^ j) *
        (polyaEPoly j (charAShift k * charXVar D t) * Real.exp (-(charAShift k * charXVar D t)))) =
        charRTerm D χZ ε j k := by funext t; unfold charRTerm; ring
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    unfold charRTerm
    have hz_ne : 2 * (charAShift k * charXVar D u) ≠ 0 := mul_ne_zero two_ne_zero hz_pos.ne'
    have hp : (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ j * (-1) := pow_succ (-1) j
    have hcancel : -polyaEPoly (j + 1) (charAShift k * charXVar D u) / (2 * (charAShift k * charXVar D u)) *
        Real.exp (-(charAShift k * charXVar D u)) * (2 * (charAShift k * charXVar D u)) =
        -polyaEPoly (j + 1) (charAShift k * charXVar D u) * Real.exp (-(charAShift k * charXVar D u)) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hz_ne]
    rw [hcancel, hp]; ring
  have hd0 : ∀ z, z ≠ 0 → HasDerivAt (fun t => polyaEPoly 0 t * Real.exp (-t)) ((-(polyaEPoly 1 z) / (2 * z)) * Real.exp (-z)) z := fun z hz => by
    simp only [polyaEPoly, one_mul]
    refine (hasDerivAt_neg z).exp.congr_deriv ?_
    field_simp [hz]
  have hd1 : ∀ z, z ≠ 0 → HasDerivAt (fun t => polyaEPoly 1 t * Real.exp (-t)) ((-(polyaEPoly 2 z) / (2 * z)) * Real.exp (-z)) z := fun z hz => by
    simp only [polyaEPoly]
    refine (((hasDerivAt_id z).const_mul 2).mul (hasDerivAt_neg z).exp).congr_deriv ?_
    simp only [id_eq]; field_simp [hz]; ring
  have hd2 : ∀ z, z ≠ 0 → HasDerivAt (fun t => polyaEPoly 2 t * Real.exp (-t)) ((-(polyaEPoly 3 z) / (2 * z)) * Real.exp (-z)) z := fun z hz => by
    simp only [polyaEPoly]
    have hP : HasDerivAt (fun t : ℝ => 4 * t ^ 2 - 4 * t) (8 * z - 4) z := by
      have h1 : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * z) z := by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 z).const_mul 4).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => 4 * t) 4 z := by simpa using (hasDerivAt_id z).const_mul 4
      exact h1.sub h2
    refine (hP.mul (hasDerivAt_neg z).exp).congr_deriv ?_
    field_simp [hz]; ring
  have hd3 : ∀ z, z ≠ 0 → HasDerivAt (fun t => polyaEPoly 3 t * Real.exp (-t)) ((-(polyaEPoly 4 z) / (2 * z)) * Real.exp (-z)) z := fun z hz => by
    simp only [polyaEPoly]
    have hP : HasDerivAt (fun t : ℝ => 8 * t ^ 3 - 24 * t ^ 2 + 8 * t) (24 * z ^ 2 - 48 * z + 8) z := by
      have h1 : HasDerivAt (fun t : ℝ => 8 * t ^ 3) (24 * z ^ 2) z :=
        ((hasDerivAt_pow 3 z).const_mul 8).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => 24 * t ^ 2) (48 * z) z :=
        ((hasDerivAt_pow 2 z).const_mul 24).congr_deriv (by ring)
      have h3 : HasDerivAt (fun t : ℝ => 8 * t) 8 z := by simpa using (hasDerivAt_id z).const_mul 8
      exact (h1.sub h2).add h3
    refine (hP.mul (hasDerivAt_neg z).exp).congr_deriv ?_
    field_simp [hz]; ring
  exact ⟨step 0 hd0, step 1 hd1, step 2 hd2, step 3 hd3⟩

private theorem polyaEPoly_abs_le_16_pow4 (j : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    |polyaEPoly j z| ≤ 16 * z ^ 4 := by
  have hz2 : z ≤ z ^ 2 := by nlinarith
  have hz3 : z ^ 2 ≤ z ^ 3 := by nlinarith
  have hz4 : z ^ 3 ≤ z ^ 4 := by nlinarith
  rcases j with _ | _ | _ | _ | j'
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z - 1)]
  · simp only [polyaEPoly]; rw [abs_le]
    constructor
    · have h1 : -16 * z ^ 4 ≤ 16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z := by
        have hsq : 0 ≤ 32 * z * (z - 1) ^ 2 := by positivity
        nlinarith [sq_nonneg (z - 2)]
      linarith
    · have h2 : 0 ≤ 96 * z ^ 3 - 112 * z ^ 2 + 16 * z := by
        have hfac : 96 * z ^ 3 - 112 * z ^ 2 + 16 * z = 16 * z * (z - 1) * (6 * z - 1) := by ring
        rw [hfac]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith

private theorem summable_exp_neg_charAShift {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * charAShift k)) := by
  have hgeo : Summable (fun k : ℕ => (Real.exp (-4 * c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hgeo
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [(charAShift_props k).2.1])

theorem charRTerm_local_bound {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) (ε : CharParity) (j : ℕ) {u₀ : ℝ} (hu₀ : -(1 / 10 : ℝ) < u₀) :
    ∃ r c₀ M : ℝ, 0 < r ∧ 0 < c₀ ∧ 0 ≤ M ∧ (∀ u ∈ Metric.ball u₀ r, -(1 / 10 : ℝ) < u) ∧
      ∀ k : ℕ, ∀ u ∈ Metric.ball u₀ r, ‖charRTerm D χZ ε j k u‖ ≤ M * Real.exp (-c₀ * charAShift k) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  let r : ℝ := (u₀ + 1 / 10) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hmem_gt : ∀ u ∈ Metric.ball u₀ r, -(1 / 10 : ℝ) < u := fun u hu => by
    have h1 := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hu)).1
    dsimp only [r] at h1; linarith
  have hmem_lt : ∀ u ∈ Metric.ball u₀ r, u < u₀ + r := fun u hu => by
    have h1 := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hu)).2; linarith
  set xmin : ℝ := (Real.pi / (D : ℝ)) * Real.exp (-(1 / 5 : ℝ))
  have hxmin_pos : 0 < xmin := by dsimp only [xmin]; positivity
  set xmax : ℝ := (Real.pi / (D : ℝ)) * Real.exp (2 * (u₀ + r))
  have hxmax_pos : 0 < xmax := by dsimp only [xmax]; positivity
  set c₀ : ℝ := xmin / 2
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith
  have hpow5 : ∀ t : ℝ, 0 ≤ t → t ^ 5 * Real.exp (-t) ≤ 120 := fun t ht => by
    have h := Real.pow_div_factorial_le_exp t ht 5
    have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac] at h
    have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).mp h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]; linarith
  let M : ℝ := 256 * (1 / c₀ ^ 5 * 120) * (1 + xmax) ^ 4
  refine ⟨r, c₀, M, hr, hc₀_pos, by dsimp only [M]; positivity, hmem_gt, fun k u hu => ?_⟩
  have hxu_lo : xmin ≤ charXVar D u := by
    unfold charXVar; dsimp only [xmin]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hmem_gt u hu])) (by positivity)
  have hxu_hi : charXVar D u ≤ xmax := by
    unfold charXVar; dsimp only [xmax]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hmem_lt u hu])) (by positivity)
  have ha_pos : 0 < charAShift k := by linarith [(charAShift_props k).1]
  have ha_ge1 : 1 ≤ charAShift k := by linarith [(charAShift_props k).1]
  have hz_le : charAShift k * charXVar D u ≤ charAShift k * (1 + xmax) :=
    mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
  have hE_le : |polyaEPoly j (charAShift k * charXVar D u)| ≤ 256 * (charAShift k * (1 + xmax)) ^ 4 := by
    have hE1 : ∀ z : ℝ, 0 ≤ z → |polyaEPoly j z| ≤ 256 * (max 1 z) ^ 4 := fun z hz0 => by
      by_cases hz1 : 1 ≤ z
      · rw [max_eq_right hz1]
        exact (polyaEPoly_abs_le_16_pow4 j hz1).trans (by nlinarith [pow_nonneg hz0 4])
      · rw [max_eq_left (le_of_not_ge hz1), one_pow, mul_one]
        have hz2 : z ^ 2 ≤ 1 := by nlinarith
        have hz3 : z ^ 3 ≤ 1 := by nlinarith
        have hz4 : z ^ 4 ≤ 1 := by nlinarith
        rcases j with _ | _ | _ | _ | j'
        · simp only [polyaEPoly]; rw [abs_le]; constructor <;> linarith
        · simp only [polyaEPoly]; rw [abs_le]; constructor <;> linarith
        · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
        · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
        · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
    have hmax_le : max 1 (charAShift k * charXVar D u) ≤ charAShift k * (1 + xmax) :=
      max_le (by nlinarith) hz_le
    exact (hE1 _ (mul_nonneg ha_pos.le (by unfold charXVar; positivity))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax_le 4) (by norm_num))
  have ha5 : charAShift k ^ 5 * Real.exp (-c₀ * charAShift k) ≤ 1 / c₀ ^ 5 * 120 := by
    have h1 := hpow5 (c₀ * charAShift k) (mul_nonneg hc₀_pos.le ha_pos.le)
    rw [mul_pow, show -(c₀ * charAShift k) = -c₀ * charAShift k by ring] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hc₀_pos 5)]; linarith
  have hexp_split : Real.exp (-(charAShift k * charXVar D u)) ≤
      Real.exp (-c₀ * charAShift k) * Real.exp (-c₀ * charAShift k) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hc2 : 2 * c₀ = xmin := by dsimp only [c₀]; ring
    nlinarith
  unfold charRTerm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
  have hχ_le : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast habs ((k + 2 : ℕ) : ℤ)
  have hw_le : |charWeight ε (k + 2)| ≤ charAShift k := by
    cases ε
    · unfold charWeight; rw [abs_one]; exact ha_ge1
    · unfold charWeight; rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (charAShift_props k).2.2
  have hcw : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| ≤ charAShift k :=
    (mul_le_mul hχ_le hw_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  calc |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| *
          |polyaEPoly j (charAShift k * charXVar D u)| * Real.exp (-(charAShift k * charXVar D u))
      ≤ charAShift k * (256 * (charAShift k * (1 + xmax)) ^ 4) *
          (Real.exp (-c₀ * charAShift k) * Real.exp (-c₀ * charAShift k)) :=
        mul_le_mul (mul_le_mul hcw hE_le (abs_nonneg _) ha_pos.le) hexp_split (Real.exp_pos _).le (by positivity)
    _ = 256 * (charAShift k ^ 5 * Real.exp (-c₀ * charAShift k)) * (1 + xmax) ^ 4 * Real.exp (-c₀ * charAShift k) := by
        rw [mul_pow]; ring
    _ ≤ M * Real.exp (-c₀ * charAShift k) := by
        dsimp only [M]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha5 (by norm_num)) (by positivity))
          (Real.exp_pos _).le

theorem charRSeries_hasDerivAt {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) (ε : CharParity) {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    HasDerivAt (charRSeries D χZ ε 0) (charRSeries D χZ ε 1 u) u ∧
    HasDerivAt (charRSeries D χZ ε 1) (charRSeries D χZ ε 2 u) u ∧
    HasDerivAt (charRSeries D χZ ε 2) (charRSeries D χZ ε 3 u) u ∧
    HasDerivAt (charRSeries D χZ ε 3) (charRSeries D χZ ε 4 u) u := by
  have step : ∀ j : ℕ, (∀ k : ℕ, ∀ t : ℝ, HasDerivAt (charRTerm D χZ ε j k) (charRTerm D χZ ε (j + 1) k t) t) →
      HasDerivAt (charRSeries D χZ ε j) (charRSeries D χZ ε (j + 1) u) u := fun j hd => by
    obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := charRTerm_local_bound hD2 hlift ε (j + 1) hu
    obtain ⟨r₀, c₀', M₀, hr₀, hc₀', _, _, hbd₀⟩ := charRTerm_local_bound hD2 hlift ε j hu
    have hsum0 : Summable (fun k => charRTerm D χZ ε j k u) :=
      Summable.of_norm_bounded ((summable_exp_neg_charAShift hc₀').mul_left M₀)
        (fun k => hbd₀ k u (Metric.mem_ball_self hr₀))
    exact hasDerivAt_tsum_of_isPreconnected
      ((summable_exp_neg_charAShift hc₀).mul_left M) Metric.isOpen_ball (convex_ball u r).isPreconnected
      (fun k t _ => hd k t) (fun k t ht => hbd k t ht) (Metric.mem_ball_self hr) hsum0 (Metric.mem_ball_self hr)
  exact ⟨step 0 (fun k t => (hasDerivAt_charRTerm hD2 χZ ε k t).1),
    step 1 (fun k t => (hasDerivAt_charRTerm hD2 χZ ε k t).2.1),
    step 2 (fun k t => (hasDerivAt_charRTerm hD2 χZ ε k t).2.2.1),
    step 3 (fun k t => (hasDerivAt_charRTerm hD2 χZ ε k t).2.2.2)⟩

/-- Generic `C⁴` log-derivative chain + explicit `L''` formula + zero odd derivatives at `u = 0`. -/
theorem hasDerivAt_log_charPolyaKernel_chain {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {ε : CharParity}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (hpar : (ε = .even0 ∧ χ.Even) ∨ (ε = .odd1 ∧ χ.Odd))
    (hχ1 : χZ 1 = 1) (h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries D χZ ε 0 t) :
    let L : ℝ → ℝ := fun t => Real.log (charPolyaKernel D χZ ε t)
    (∀ u : ℝ, -(1 / 10 : ℝ) < u →
      0 < charPolyaKernel D χZ ε u ∧
      HasDerivAt (charPolyaKernel D χZ ε) (charPhiDeriv D χZ ε u) u ∧
      HasDerivAt L (charAlpha ε - 2 * charXVar D u + charRSeries D χZ ε 1 u / (1 + charRSeries D χZ ε 0 u)) u ∧
      HasDerivAt (deriv L) (iteratedDeriv 2 L u) u ∧
      iteratedDeriv 2 L u = -4 * charXVar D u +
        (charRSeries D χZ ε 2 u * (1 + charRSeries D χZ ε 0 u) - charRSeries D χZ ε 1 u ^ 2) /
          (1 + charRSeries D χZ ε 0 u) ^ 2 ∧
      HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L u) u ∧
      HasDerivAt (iteratedDeriv 3 L) (-16 * charXVar D u + charLog1RDeriv4 D χZ ε u) u) ∧
    (deriv L 0 = 0 ∧ iteratedDeriv 3 L 0 = 0) := by
  dsimp only
  let L : ℝ → ℝ := fun t => Real.log (charPolyaKernel D χZ ε t)
  let L1d1 : ℝ → ℝ := fun t => charAlpha ε - 2 * charXVar D t
  let L1d2 : ℝ → ℝ := fun t => -4 * charXVar D t
  let L1d3 : ℝ → ℝ := fun t => -8 * charXVar D t
  let D1 : ℝ → ℝ := fun t => charRSeries D χZ ε 1 t / (1 + charRSeries D χZ ε 0 t)
  let D2 : ℝ → ℝ := fun t => (charRSeries D χZ ε 2 t * (1 + charRSeries D χZ ε 0 t) - charRSeries D χZ ε 1 t ^ 2) /
    (1 + charRSeries D χZ ε 0 t) ^ 2
  let D3 : ℝ → ℝ := fun t => charRSeries D χZ ε 3 t / (1 + charRSeries D χZ ε 0 t) -
    3 * charRSeries D χZ ε 2 t * charRSeries D χZ ε 1 t / (1 + charRSeries D χZ ε 0 t) ^ 2 +
    2 * charRSeries D χZ ε 1 t ^ 3 / (1 + charRSeries D χZ ε 0 t) ^ 3
  have hPhi_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < charPolyaKernel D χZ ε t := fun t ht => by
    rw [charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε t]
    exact mul_pos (by unfold charT0; positivity) (h1R_pos t ht)
  have hT0_d : ∀ t : ℝ, HasDerivAt (charT0 D ε) (charT0 D ε t * (charAlpha ε - 2 * charXVar D t)) t := fun t => by
    unfold charT0
    have h1 : HasDerivAt (fun s => charAlpha ε * s) (charAlpha ε) t := by
      simpa using (hasDerivAt_id t).const_mul (charAlpha ε)
    have h2 := (h1.exp.const_mul 4).mul (hasDerivAt_charXVar D t).neg.exp
    refine h2.congr_deriv ?_; simp only [Pi.neg_apply]; ring
  have hPhi_d : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt (charPolyaKernel D χZ ε) (charPhiDeriv D χZ ε t) t := fun t ht => by
    have heq : charPolyaKernel D χZ ε = fun s => charT0 D ε s * (1 + charRSeries D χZ ε 0 s) :=
      funext (charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε)
    rw [heq]
    refine ((hT0_d t).mul ((charRSeries_hasDerivAt hD2 hlift ε ht).1.const_add 1)).congr_deriv ?_
    unfold charPhiDeriv; ring
  have hL_d1 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt L (L1d1 t + D1 t) t := fun t ht => by
    have hT0_pos : 0 < charT0 D ε t := by unfold charT0; positivity
    refine ((hPhi_d t ht).log (hPhi_pos t ht).ne').congr_deriv ?_
    rw [charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε t]
    unfold charPhiDeriv; dsimp only [L1d1, D1]; field_simp [hT0_pos.ne', (h1R_pos t ht).ne']
  have hL_d2 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt (deriv L) (L1d2 t + D2 t) t := fun t ht => by
    have ⟨hR1, hR2, _, _⟩ := charRSeries_hasDerivAt hD2 hlift ε ht
    have h1 : HasDerivAt L1d1 (L1d2 t) t :=
      (((hasDerivAt_charXVar D t).const_mul 2).const_sub (charAlpha ε)).congr_deriv (by dsimp only [L1d2]; ring)
    have h2 : HasDerivAt D1 (D2 t) t :=
      (hR2.div (hR1.const_add 1) (h1R_pos t ht).ne').congr_deriv (by dsimp only [D2]; ring)
    have heq : deriv L =ᶠ[𝓝 t] fun s => L1d1 s + D1 s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hL_d1 s hs).deriv
    exact (h1.add h2).congr_of_eventuallyEq heq
  have hL_d3 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt (fun s => L1d2 s + D2 s) (L1d3 t + D3 t) t := fun t ht => by
    have h1R := h1R_pos t ht
    have ⟨hR1, hR2, hR3, _⟩ := charRSeries_hasDerivAt hD2 hlift ε ht
    have h1 : HasDerivAt L1d2 (L1d3 t) t :=
      ((hasDerivAt_charXVar D t).const_mul (-4)).congr_deriv (by dsimp only [L1d3]; ring)
    have hnum := (hR3.mul (hR1.const_add 1)).sub (hR2.pow 2)
    have hden := (hR1.const_add 1).pow 2
    have h2 : HasDerivAt D2 (D3 t) t := by
      refine (hnum.div hden (pow_ne_zero 2 h1R.ne')).congr_deriv ?_
      dsimp only [D3]; simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp [h1R.ne']; ring
    exact h1.add h2
  have hchain : ∀ u : ℝ, -(1 / 10 : ℝ) < u →
      0 < charPolyaKernel D χZ ε u ∧
      HasDerivAt (charPolyaKernel D χZ ε) (charPhiDeriv D χZ ε u) u ∧
      HasDerivAt L (L1d1 u + D1 u) u ∧ HasDerivAt (deriv L) (iteratedDeriv 2 L u) u ∧
      iteratedDeriv 2 L u = L1d2 u + D2 u ∧ HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L u) u ∧
      HasDerivAt (iteratedDeriv 3 L) (-16 * charXVar D u + charLog1RDeriv4 D χZ ε u) u := fun u hu => by
    have h1R := h1R_pos u hu
    have ⟨hR1, hR2, hR3, hR4⟩ := charRSeries_hasDerivAt hD2 hlift ε hu
    have hd2_eq : iteratedDeriv 2 L =ᶠ[𝓝 u] fun s => L1d2 s + D2 s := by
      filter_upwards [Ioi_mem_nhds hu] with s hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact (hL_d2 s hs).deriv
    have heq3 : iteratedDeriv 3 L =ᶠ[𝓝 u] fun s => L1d3 s + D3 s := by
      filter_upwards [Ioi_mem_nhds hu] with s hs
      have hd2_s : iteratedDeriv 2 L =ᶠ[𝓝 s] fun t => L1d2 t + D2 t := by
        filter_upwards [Ioi_mem_nhds hs] with t ht
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact (hL_d2 t ht).deriv
      rw [iteratedDeriv_succ, hd2_s.deriv_eq]; exact (hL_d3 s hs).deriv
    have h1 : HasDerivAt L1d3 (-16 * charXVar D u) u :=
      ((hasDerivAt_charXVar D u).const_mul (-8)).congr_deriv (by ring)
    have ht1 := hR4.div (hR1.const_add 1) h1R.ne'
    have ht2' := ((hR3.const_mul 3).mul hR2).div ((hR1.const_add 1).pow 2) (pow_ne_zero 2 h1R.ne')
    have ht3 := ((hR2.pow 3).const_mul 2).div ((hR1.const_add 1).pow 3) (pow_ne_zero 3 h1R.ne')
    have h2 : HasDerivAt D3 (charLog1RDeriv4 D χZ ε u) u := by
      refine ((ht1.sub ht2').add ht3).congr_deriv ?_
      unfold charLog1RDeriv4; simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply]
      field_simp [h1R.ne']; ring
    have hd2_u : HasDerivAt (deriv L) (iteratedDeriv 2 L u) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, (hL_d2 u hu).deriv]; exact hL_d2 u hu
    have hd2_val : iteratedDeriv 2 L u = L1d2 u + D2 u := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact (hL_d2 u hu).deriv
    have hd3_u : HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L u) u := by
      have hval3 : iteratedDeriv 3 L u = L1d3 u + D3 u := by
        rw [iteratedDeriv_succ, hd2_eq.deriv_eq]; exact (hL_d3 u hu).deriv
      rw [hval3]
      exact (hL_d3 u hu).congr_of_eventuallyEq hd2_eq
    exact ⟨hPhi_pos u hu, hPhi_d u hu, hL_d1 u hu, hd2_u, hd2_val, hd3_u, (h1.add h2).congr_of_eventuallyEq heq3⟩
  have hL_even : ∀ t : ℝ, L (-t) = L t := fun t => by
    dsimp only [L]; rw [charPolyaKernel_even hD2 hprim hinv hroot hlift hpar t]
  have h_d1_odd : ∀ t : ℝ, -(1 / 10 : ℝ) < t → t < 1 / 10 → deriv L (-t) = -deriv L t := fun t hlo hhi => by
    have hd_neg := (hchain (-t) (by linarith)).2.2.1
    have hcomp := (hd_neg.comp t (hasDerivAt_neg t)).congr_of_eventuallyEq (Eventually.of_forall fun s => (hL_even s).symm)
    have hd_t := (hchain t hlo).2.2.1
    linarith [hcomp.unique hd_t, hd_neg.deriv, hd_t.deriv]
  have hd1_0 : deriv L 0 = 0 := by have h := h_d1_odd 0 (by norm_num) (by norm_num); rw [neg_zero] at h; linarith
  have h_d2_even : ∀ t : ℝ, -(1 / 10 : ℝ) < t → t < 1 / 10 → iteratedDeriv 2 L (-t) = iteratedDeriv 2 L t := fun t hlo hhi => by
    have hd_neg := (hchain (-t) (by linarith)).2.2.2.1
    have hcomp := hd_neg.comp t (hasDerivAt_neg t)
    have heq : (fun s => -deriv L s) =ᶠ[𝓝 t] (deriv L ∘ Neg.neg) := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with s hs; exact (h_d1_odd s hs.1 hs.2).symm
    linarith [(hcomp.congr_of_eventuallyEq heq).unique (hchain t hlo).2.2.2.1.neg]
  have hd3_0 : iteratedDeriv 3 L 0 = 0 := by
    have hd_0 := (hchain 0 (by norm_num)).2.2.2.2.2.1
    have hd_0' : HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L 0) (-0) := by simpa only [neg_zero] using hd_0
    have hcomp := hd_0'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have heq : iteratedDeriv 2 L =ᶠ[𝓝 (0 : ℝ)] (iteratedDeriv 2 L ∘ Neg.neg) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 10 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 10)] with s hs
      exact (h_d2_even s hs.1 hs.2).symm
    linarith [(hcomp.congr_of_eventuallyEq heq).unique hd_0]
  exact ⟨hchain, hd1_0, hd3_0⟩

-- ============================================================================
-- SECTION 3: GENERIC `L'''' ≤ 0` → UNCONDITIONAL ALL-`n` DEGREE-2 TURÁN ENGINE
-- ============================================================================

/-- **Generic Character All-`n` Degree-2 Turán–Jensen Engine:**
    For ANY real primitive character `(D, χ, χZ, ε)` (`rootNumber = 1`, `χZ 1 = 1`), once:
    1. `0 < 1 + charRSeries D χZ ε 0 u` for all `u > -1/10`,
    2. `|R_0(u)| ≤ B` and `|R_1(u)| ≤ B` for all `u ≥ 0`, and
    3. `L''''(u) = -16 x_D(u) + charLog1RDeriv4 D χZ ε u ≤ 0` for all `u ≥ 0`,
    this proves unconditionally for EVERY `n : ℕ`:
    `0 < γ_n ∧ γ_n * γ_{n+2} ≤ γ_{n+1}^2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)`! -/
theorem char_all_n_turan_and_deg2_jensen_of_deriv4_nonpos
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {ε : CharParity}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (hpar : (ε = .even0 ∧ χ.Even) ∨ (ε = .odd1 ∧ χ.Odd))
    (hχ1 : χZ 1 = 1)
    (h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries D χZ ε 0 t)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hR_bd : ∀ u : ℝ, 0 ≤ u → |charRSeries D χZ ε 0 u| ≤ B ∧ |charRSeries D χZ ε 1 u| ≤ B)
    (hL4 : ∀ u : ℝ, 0 ≤ u → -16 * charXVar D u + charLog1RDeriv4 D χZ ε u ≤ 0) (n : ℕ) :
    let γ := charPolyaJensenGamma D χZ ε
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hfull := hasDerivAt_log_charPolyaKernel_chain hD2 hprim hinv hroot hlift hpar hχ1 h1R_pos
  have hchain := hfull.1
  have hodd0 := hfull.2
  let Φ := charPolyaKernel D χZ ε
  let Φ' := charPhiDeriv D χZ ε
  let L : ℝ → ℝ := fun u => Real.log (Φ u)
  have hL3_anti : AntitoneOn (iteratedDeriv 3 L) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hchain u (by linarith [Set.mem_Ici.mp hu])).2.2.2.2.2.2.continuousAt)
      (fun u hu => (hchain u (by linarith [show (0 : ℝ) < u by simpa [interior_Ici] using hu])).2.2.2.2.2.2.differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hchain u (by linarith)).2.2.2.2.2.2.deriv]; exact hL4 u hu0
  have hL2_anti : AntitoneOn (iteratedDeriv 2 L) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hchain u (by linarith [Set.mem_Ici.mp hu])).2.2.2.2.2.1.continuousAt)
      (fun u hu => (hchain u (by linarith [show (0 : ℝ) < u by simpa [interior_Ici] using hu])).2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hchain u (by linarith)).2.2.2.2.2.1.deriv]
        exact (hL3_anti (le_refl (0 : ℝ)) hu0 hu0).trans_eq hodd0.2
  have huL2_le_L1 : ∀ u ∈ Set.Ioi (0 : ℝ), u * iteratedDeriv 2 L u ≤ deriv L u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (deriv L) (iteratedDeriv 2 L) hu_pos
      (continuousOn_of_forall_continuousAt fun t ht => (hchain t (by linarith [ht.1])).2.2.2.1.continuousAt)
      (fun t ht => (hchain t (by linarith [ht.1])).2.2.2.1)
    rw [hodd0.1, sub_zero, sub_zero] at hξ_eq
    have hanti : iteratedDeriv 2 L u ≤ deriv L u / u := hξ_eq ▸ hL2_anti hξ_mem.1.le hu_pos.le hξ_mem.2.le
    have hmul := mul_le_mul_of_nonneg_left hanti hu_pos.le
    rwa [mul_div_cancel₀ _ hu_pos.ne'] at hmul
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -deriv L t / t) ((deriv L u - u * iteratedDeriv 2 L u) / u ^ 2) u := fun u hu => by
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    refine ((hchain u (by linarith [Set.mem_Ioi.mp hu])).2.2.2.1.neg.div (hasDerivAt_id u) hu_ne).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply]; field_simp [hu_ne]; ring
  have hmono_L : MonotoneOn (fun t : ℝ => -deriv L t / t) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hF_deriv u hu).continuousAt)
      (fun u hu => (hF_deriv u (by simpa [interior_Ioi] using hu)).differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu_mem : u ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hu
        rw [(hF_deriv u hu_mem).deriv]; exact div_nonneg (by linarith [huL2_le_L1 u hu_mem]) (sq_nonneg u)
  have hL_d1 : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt L (Φ' u / Φ u) u := fun u hu =>
    (hchain u (by linarith [Set.mem_Ici.mp hu])).2.1.log (hchain u (by linarith [Set.mem_Ici.mp hu])).1.ne'
  have hmono : MonotoneOn (fun u : ℝ => -Φ' u / (u * Φ u)) (Set.Ioi 0) := fun a ha b hb hab => by
    have hfa : -Φ' a / (a * Φ a) = -deriv L a / a := by rw [(hL_d1 a (Set.mem_Ioi.mp ha).le).deriv]; ring
    have hfb : -Φ' b / (b * Φ b) = -deriv L b / b := by rw [(hL_d1 b (Set.mem_Ioi.mp hb).le).deriv]; ring
    dsimp only; rw [hfa, hfb]; exact hmono_L ha hb hab
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u := fun u hu => (hchain u (by linarith [Set.mem_Ioi.mp hu])).1
  have hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0 :=
    (hchain 0 (by norm_num)).2.1.continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u := fun u hu =>
    (hchain u (by linarith [Set.mem_Ioi.mp hu])).2.1
  have hT0_dom : ∀ A : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      charT0 D ε u * Real.exp (A * u) ≤ M * Real.exp (-u) := fun A => by
    obtain ⟨M, hM, hMbd⟩ := double_exp_dom_exp (by positivity : (0 : ℝ) < Real.pi / (D : ℝ)) (A + charAlpha ε)
    refine ⟨4 * M, by positivity, fun u hu => ?_⟩
    unfold charT0 charXVar
    have harg : 4 * Real.exp (charAlpha ε * u) * Real.exp (-(Real.pi / (D : ℝ) * Real.exp (2 * u))) * Real.exp (A * u) =
        4 * Real.exp ((A + charAlpha ε) * u - (Real.pi / (D : ℝ)) * Real.exp (2 * u)) := by
      rw [mul_assoc 4, mul_assoc 4, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [harg, mul_assoc]; exact mul_le_mul_of_nonneg_left (hMbd u hu) (by norm_num)
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hpow_exp : ∀ (m : ℕ) {u : ℝ}, 0 ≤ u → u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u := fun m {u} hu =>
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
  have hphi_le : ∀ u : ℝ, 0 ≤ u → Φ u ≤ (1 + B) * charT0 D ε u := fun u hu => by
    dsimp only [Φ]; rw [charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε u]
    have hT0_nn : 0 ≤ charT0 D ε u := by unfold charT0; positivity
    nlinarith [(abs_le.mp (hR_bd u hu).1).2]
  have hpow_phi_bd : ∀ (m : ℕ), ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → u ^ m * Φ u ≤ C * Real.exp (-u) := fun m => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 1
    refine ⟨(1 + B) * (Nat.factorial m : ℝ) * M, fun u hu => ?_⟩
    calc u ^ m * Φ u ≤ ((Nat.factorial m : ℝ) * Real.exp u) * ((1 + B) * charT0 D ε u) :=
          mul_le_mul (hpow_exp m hu) (hphi_le u hu) (hchain u (by linarith)).1.le (by positivity)
      _ = (1 + B) * (Nat.factorial m : ℝ) * (charT0 D ε u * Real.exp (1 * u)) := by rw [one_mul]; ring
      _ ≤ (1 + B) * (Nat.factorial m : ℝ) * (M * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hMbd u hu) (by positivity)
      _ = (1 + B) * (Nat.factorial m : ℝ) * M * Real.exp (-u) := by ring
  have hint_mom : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * Φ u) (Set.Ioi 0) := fun k => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * k)
    refine (hint_e.const_mul C).mono'
      (((continuous_pow (2 * k)).continuousOn.mul
        (continuousOn_of_forall_continuousAt fun u hu => (hderiv u hu).continuousAt)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le)]
    exact hCbd u (Set.mem_Ioi.mp hu).le
  have hint_der : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0) := fun k => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 3
    have hcont_der : ContinuousOn Φ' (Set.Ioi 0) := by
      dsimp only [Φ']; unfold charPhiDeriv
      refine ContinuousOn.mul (by unfold charT0 charXVar; fun_prop)
        (ContinuousOn.add (ContinuousOn.mul (by unfold charXVar; fun_prop)
          (continuousOn_const.add (continuousOn_of_forall_continuousAt fun u hu =>
            (charRSeries_hasDerivAt hD2 hlift ε (by linarith [Set.mem_Ioi.mp hu])).1.continuousAt)))
          (continuousOn_of_forall_continuousAt fun u hu =>
            (charRSeries_hasDerivAt hD2 hlift ε (by linarith [Set.mem_Ioi.mp hu])).2.1.continuousAt))
    let K : ℝ := (2 + 4) * (1 + B) + B
    refine (hint_e.const_mul (K * (Nat.factorial (2 * k + 1) : ℝ) * M)).mono'
      (((continuous_pow (2 * k + 1)).continuousOn.mul hcont_der).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hder_le : |Φ' u| ≤ K * charT0 D ε u * Real.exp (2 * u) := by
      dsimp only [Φ', K]; unfold charPhiDeriv
      have hT0_nn : 0 ≤ charT0 D ε u := by unfold charT0; positivity
      have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
      have hx_nn : 0 ≤ charXVar D u := by unfold charXVar; positivity
      have hx_le : charXVar D u ≤ 2 * Real.exp (2 * u) := by
        unfold charXVar
        have hpiD : Real.pi / (D : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hD_pos]; linarith [Real.pi_lt_four, show (2 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD2]
        nlinarith [Real.exp_pos (2 * u)]
      have hα_bd : 0 ≤ charAlpha ε ∧ charAlpha ε ≤ 2 := by cases ε <;> unfold charAlpha <;> norm_num
      have hR0 := abs_le.mp (hR_bd u hu0).1
      have hR1 : |charRSeries D χZ ε 1 u| ≤ B := (hR_bd u hu0).2
      have h1 : |charAlpha ε - 2 * charXVar D u| ≤ (2 + 4) * Real.exp (2 * u) := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |1 + charRSeries D χZ ε 0 u| ≤ 1 + B := by rw [abs_le]; constructor <;> linarith
      have hbr : |(charAlpha ε - 2 * charXVar D u) * (1 + charRSeries D χZ ε 0 u) + charRSeries D χZ ε 1 u| ≤
          ((2 + 4) * (1 + B) + B) * Real.exp (2 * u) :=
        (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (charAlpha ε - 2 * charXVar D u)])
      rw [abs_mul, abs_of_nonneg hT0_nn]; nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    calc u ^ (2 * k + 1) * |Φ' u|
        ≤ ((Nat.factorial (2 * k + 1) : ℝ) * Real.exp u) * (K * charT0 D ε u * Real.exp (2 * u)) :=
          mul_le_mul (hpow_exp (2 * k + 1) hu0) hder_le (abs_nonneg _) (by positivity)
      _ = K * (Nat.factorial (2 * k + 1) : ℝ) * (charT0 D ε u * Real.exp (3 * u)) := by
          have he3 : Real.exp u * Real.exp (2 * u) = Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination K * (Nat.factorial (2 * k + 1) : ℝ) * charT0 D ε u * he3
      _ ≤ K * (Nat.factorial (2 * k + 1) : ℝ) * (M * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left (hMbd u hu0) (by dsimp only [K]; positivity)
      _ = K * (Nat.factorial (2 * k + 1) : ℝ) * M * Real.exp (-u) := by ring
  have htend : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0) := fun k => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * k + 1)
    exact squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (hchain u (by linarith)).1.le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hCbd u hu)
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
  exact turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone hpos hcont0 hderiv hint_mom hint_der htend hmono n

end

#print axioms charPolyaKernel_even
#print axioms charPolyaKernel_eq_T0_mul_one_add_R
#print axioms charRSeries_hasDerivAt
#print axioms hasDerivAt_log_charPolyaKernel_chain
#print axioms char_all_n_turan_and_deg2_jensen_of_deriv4_nonpos

end ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
