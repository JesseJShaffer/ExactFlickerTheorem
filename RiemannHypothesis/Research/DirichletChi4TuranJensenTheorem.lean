module

public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
public import RiemannHypothesis.Research.PolyaLogDeriv4Decomposition

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants

@[expose] public section

-- ============================================================================
-- SECTION 1: `χ_{-4}` PÓLYA KERNEL, EXACT LEADING-FACTORIZATION & EVENNESS
-- ============================================================================

/-- Integer-valued primitive odd character `χ_{-4} : ℤ → ℤ` (`ZMod.χ₄`). -/
def chi4Z (n : ℤ) : ℤ := ZMod.χ₄ (n : ZMod 4)

/-- Exponential coordinate `x(u) = (π / 4) e^{2u}` for `Φ_{χ_{-4}}(u)`. -/
noncomputable def chi4XVar (u : ℝ) : ℝ := (Real.pi / 4) * Real.exp (2 * u)

/-- Leading `k = 0` term `T_0(u) = 4 e^{3u/2} e^{-x(u)}` of `Φ_{χ_{-4}}(u)`. -/
noncomputable def chi4T0 (u : ℝ) : ℝ := 4 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-chi4XVar u)

/-- Exponential shift `a_k = (2k + 3)^2 - 1 = 4 (k + 1)(k + 2)` (`8, 24, 48, ...`). -/
noncomputable def chi4AShift (k : ℕ) : ℝ := ((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1

/-- Explicit `j`-th derivative `r_k^{(j)}(u)` of `(-1)^{k+1} (2k + 3) e^{-a_k x(u)}`. -/
noncomputable def chi4RTerm (j k : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * ((2 * k + 3 : ℕ) : ℝ) *
    ((-1 : ℝ) ^ j * polyaEPoly j (chi4AShift k * chi4XVar u) *
      Real.exp (-(chi4AShift k * chi4XVar u)))

/-- Termwise `j`-th derivative `R^{(j)}(u) = ∑_{k=0}^∞ r_k^{(j)}(u)` of `R = Φ_{χ_{-4}}/T_0 - 1`. -/
noncomputable def chi4RSeries (j : ℕ) (u : ℝ) : ℝ := ∑' k : ℕ, chi4RTerm j k u

/-- Exact `χ_{-4}` Pólya kernel `Φ_{χ_{-4}}(u) = charPolyaKernel 4 chi4Z .odd1 u`. -/
noncomputable def chi4Phi (u : ℝ) : ℝ := charPolyaKernel 4 chi4Z .odd1 u

/-- Explicit derivative `Φ_{χ_{-4}}'(u)` via `Φ_{χ_{-4}} = T_0 (1 + R)`. -/
noncomputable def chi4PhiDeriv (u : ℝ) : ℝ :=
  chi4T0 u * (((3 / 2 : ℝ) - 2 * chi4XVar u) * (1 + chi4RSeries 0 u) + chi4RSeries 1 u)

/-- Exact 4th derivative `(log(1 + R))''''(u)` for `Φ_{χ_{-4}}`. -/
noncomputable def chi4Log1RDeriv4 (u : ℝ) : ℝ :=
  let R := chi4RSeries 0 u; let R1 := chi4RSeries 1 u; let R2 := chi4RSeries 2 u
  let R3 := chi4RSeries 3 u; let R4 := chi4RSeries 4 u
  R4 / (1 + R) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R) ^ 2 +
    12 * R2 * R1 ^ 2 / (1 + R) ^ 3 - 6 * R1 ^ 4 / (1 + R) ^ 4

private theorem chi4Z_two_mul_add_one (k : ℕ) :
    (chi4Z ((2 * k + 1 : ℕ) : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
  unfold chi4Z
  rw [Int.cast_natCast]
  have hdm := Nat.div_add_mod k 2
  rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp (Nat.mod_lt k (by norm_num : 0 < 2))) with h0 | h1
  · have hk0 : k % 2 = 0 := Nat.lt_one_iff.mp h0
    have heq : 2 * k + 1 = 4 * (k / 2) + 1 := by linarith
    rw [heq, Nat.cast_add, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by rfl, zero_mul, zero_add, Nat.cast_one,
      show ZMod.χ₄ (1 : ZMod 4) = 1 by rfl, Int.cast_one, show k = 2 * (k / 2) by linarith, pow_mul,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
  · have hk1 : k % 2 = 1 := h1
    have heq : 2 * k + 1 = 4 * (k / 2) + 3 := by linarith
    rw [heq, Nat.cast_add, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by rfl, zero_mul, zero_add,
      show ((3 : ℕ) : ZMod 4) = (3 : ZMod 4) by rfl, show ZMod.χ₄ (3 : ZMod 4) = -1 by rfl,
      Int.cast_neg, Int.cast_one, show k = 2 * (k / 2) + 1 by linarith, pow_succ, pow_mul,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]

private theorem chi4Z_two_mul_add_two (k : ℕ) :
    chi4Z ((2 * k + 2 : ℕ) : ℤ) = 0 := by
  unfold chi4Z
  rw [Int.cast_natCast]
  have hlt := Nat.mod_lt k (by norm_num : 0 < 2)
  have hdm := Nat.div_add_mod k 2
  rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
  · have hk0 : k % 2 = 0 := Nat.lt_one_iff.mp h0
    have heq : 2 * k + 2 = 4 * (k / 2) + 2 := by linarith
    rw [heq, Nat.cast_add, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by rfl, zero_mul, zero_add]; rfl
  · have hk1 : k % 2 = 1 := h1
    have heq : 2 * k + 2 = 4 * (k / 2 + 1) := by linarith
    rw [heq, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by rfl, zero_mul]; rfl

private theorem chi4AShift_props (k : ℕ) :
    8 ≤ chi4AShift k ∧ 8 + 16 * (k : ℝ) ≤ chi4AShift k ∧
    ((2 * k + 3 : ℕ) : ℝ) ≤ chi4AShift k := by
  unfold chi4AShift
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h16 : 8 + 16 * (k : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1 := by
    cases k with
    | zero => norm_num
    | succ m => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  push_cast at h16 ⊢
  exact ⟨by nlinarith, h16, by nlinarith⟩

private theorem chi4Phi_even (u : ℝ) : chi4Phi (-u) = chi4Phi u := by
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hprim := h4.1
  have hinv := h4.2.1
  have hroot := h4.2.2.1
  have hlift : IsRealCharLift 4 char4C chi4Z := h4.2.2.2.1
  have hodd : char4C.Odd := char4_char8_primitive_and_lifts.1.2.2.1
  have hfeC := (complexParityThetaKernel_feq_and_rootNumber_norm hprim).1 (t := Real.exp (2 * u)) (Real.exp_pos _)
  simp only [hodd.not_even, ↓reduceIte, hroot, one_mul, hinv] at hfeC
  have hth_eq : ∀ t : ℝ, 0 < t → complexParityThetaKernel 4 char4C t = (realParityTheta 4 chi4Z .odd1 t : ℂ) := fun t ht => by
    have h1 : complexParityThetaKernel 4 char4C t = parityThetaKernel 4 chi4Z .odd1 t := by
      unfold complexParityThetaKernel parityThetaKernel
      simp only [hodd.not_even, ↓reduceIte]
      exact tsum_congr fun n => by rw [← hlift.1 n]
    rw [h1]
    have hbr := (realParityTheta_bridge_and_oddThetaAntideriv_ftc (by norm_num) hlift).1 ht
    simp only [hodd.not_even, ↓reduceIte] at hbr
    exact hbr
  have hexp_inv : 1 / Real.exp (2 * u) = Real.exp (2 * (-u)) := by
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  rw [hexp_inv, hth_eq (Real.exp (2 * (-u))) (Real.exp_pos _), hth_eq (Real.exp (2 * u)) (Real.exp_pos _)] at hfeC
  have hfeR : realParityTheta 4 chi4Z .odd1 (Real.exp (2 * (-u))) =
      Real.exp (3 * u) * realParityTheta 4 chi4Z .odd1 (Real.exp (2 * u)) := by
    have hre := congrArg Complex.re hfeC
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    rw [← Real.exp_mul, show 2 * u * (3 / 2 : ℝ) = 3 * u by ring] at hre
    exact hre
  unfold chi4Phi charPolyaKernel
  rw [hfeR]
  have he : Real.exp (3 * u) * Real.exp ((3 / 2 : ℝ) * -u) = Real.exp ((3 / 2 : ℝ) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination 2 * realParityTheta 4 chi4Z .odd1 (Real.exp (2 * u)) * he

private theorem chi4Phi_eq_T0_mul_one_add_R (u : ℝ) :
    chi4Phi u = chi4T0 u * (1 + chi4RSeries 0 u) := by
  have hodd_sum : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4)) := by
    have hbase := summable_nat_pow_exp_neg_sq (c := Real.pi * Real.exp (2 * u) / 4) (by positivity) 1
    refine Summable.of_norm_bounded (hbase.comp_injective (fun a b (h : 2 * a = 2 * b) => by linarith)) fun k => ?_
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _), pow_one,
      show -Real.pi * ((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4 =
        -(Real.pi * Real.exp (2 * u) / 4) * ((2 * k + 1 : ℕ) : ℝ) ^ 2 by ring]
  have hreal_eq : realParityTheta 4 chi4Z .odd1 (Real.exp (2 * u)) =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4) := by
    unfold realParityTheta; dsimp only; congr 1
    apply tsum_eq_tsum_of_ne_zero_bij (fun k => 2 * k.1)
    · rintro ⟨a, _⟩ ⟨b, _⟩ (h : 2 * a = 2 * b); ext; linarith
    · intro n hn
      rw [Function.mem_support] at hn
      have hdm := Nat.div_add_mod n 2
      rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp (Nat.mod_lt n (by norm_num : 0 < 2))) with h0 | h1
      · have hn0 : n % 2 = 0 := Nat.lt_one_iff.mp h0
        have heq : 2 * (n / 2) = n := by linarith
        refine ⟨⟨n / 2, ?_⟩, heq⟩
        rw [Function.mem_support]; intro hzero; apply hn
        rw [← heq, chi4Z_two_mul_add_one, Nat.cast_ofNat]; exact hzero
      · exfalso; apply hn
        have hn1 : n % 2 = 1 := h1
        rw [show n + 1 = 2 * (n / 2) + 2 by linarith, chi4Z_two_mul_add_two]; simp
    · rintro ⟨k, _⟩; dsimp only; rw [chi4Z_two_mul_add_one, Nat.cast_ofNat]
  unfold chi4Phi charPolyaKernel chi4RSeries; dsimp only
  rw [hreal_eq, hodd_sum.tsum_eq_zero_add]
  have hterm0 : 2 * (2 * ((-1 : ℝ) ^ 0 * ((2 * 0 + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((2 * 0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4))) * Real.exp ((3 / 2 : ℝ) * u) = chi4T0 u := by
    unfold chi4T0 chi4XVar; simp only [pow_zero, mul_zero, zero_add, Nat.cast_one, one_mul, mul_one, one_pow]
    rw [show -Real.pi * Real.exp (2 * u) / 4 = -(Real.pi / 4 * Real.exp (2 * u)) by ring]; ring
  have hshift : ∀ k : ℕ, 4 * Real.exp ((3 / 2 : ℝ) * u) *
      ((-1 : ℝ) ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4)) =
      chi4T0 u * chi4RTerm 0 k u := fun k => by
    unfold chi4T0 chi4RTerm chi4AShift chi4XVar polyaEPoly
    simp only [pow_zero, one_mul]; rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
    rw [show Real.exp (-Real.pi * ((2 * k + 3 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4) =
        Real.exp (-(Real.pi / 4 * Real.exp (2 * u))) *
          Real.exp (-((((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi / 4 * Real.exp (2 * u)))) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  have hleft : 2 * (2 * ((-1 : ℝ) ^ 0 * ((2 * 0 + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((2 * 0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4) +
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
          Real.exp (-Real.pi * ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4))) *
        Real.exp ((3 / 2 : ℝ) * u) =
      chi4T0 u + ∑' k : ℕ, 4 * Real.exp ((3 / 2 : ℝ) * u) *
        ((-1 : ℝ) ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
          Real.exp (-Real.pi * ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) / 4)) := by
    rw [tsum_mul_left]; linear_combination hterm0
  rw [hleft, mul_add, mul_one, ← tsum_mul_left]; congr 1; exact tsum_congr hshift

-- ============================================================================
-- SECTION 2: `C⁴` TERMWISE DERIVATIVE ENGINE & ZERO-DERIVATIVES AT `u = 0`
-- ============================================================================

private theorem chi4XVar_gt_three_fifths {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    3 / 5 < chi4XVar u := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hexp : (4 / 5 : ℝ) < Real.exp (2 * u) := by
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    exact h1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  unfold chi4XVar; nlinarith

private theorem hasDerivAt_chi4XVar (u : ℝ) : HasDerivAt chi4XVar (2 * chi4XVar u) u := by
  unfold chi4XVar
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  refine (h2.exp.const_mul (Real.pi / 4)).congr_deriv ?_; ring

private theorem hasDerivAt_chi4RTerm (k : ℕ) (u : ℝ) :
    HasDerivAt (chi4RTerm 0 k) (chi4RTerm 1 k u) u ∧
    HasDerivAt (chi4RTerm 1 k) (chi4RTerm 2 k u) u ∧
    HasDerivAt (chi4RTerm 2 k) (chi4RTerm 3 k u) u ∧
    HasDerivAt (chi4RTerm 3 k) (chi4RTerm 4 k u) u := by
  set a := chi4AShift k
  set c : ℝ := (-1 : ℝ) ^ (k + 1) * ((2 * k + 3 : ℕ) : ℝ)
  have hz : HasDerivAt (fun t => a * chi4XVar t) (2 * (a * chi4XVar u)) u := by
    refine ((hasDerivAt_chi4XVar u).const_mul a).congr_deriv ?_; ring
  have hex : HasDerivAt (fun t => Real.exp (-(a * chi4XVar t)))
      (Real.exp (-(a * chi4XVar u)) * -(2 * (a * chi4XVar u))) u := hz.neg.exp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold chi4RTerm; simp only [polyaEPoly, pow_zero, pow_one, one_mul]
    exact (hex.const_mul c).congr_deriv (by dsimp only [c, a]; ring)
  · unfold chi4RTerm; simp only [polyaEPoly, pow_one]
    have h1 : HasDerivAt (fun t => -1 * (2 * (a * chi4XVar t))) (-4 * (a * chi4XVar u)) u :=
      ((hz.const_mul 2).const_mul (-1)).congr_deriv (by ring)
    exact ((h1.mul hex).const_mul c).congr_deriv (by dsimp only [c, a]; ring)
  · unfold chi4RTerm; simp only [polyaEPoly]
    have h1 : HasDerivAt (fun t => (-1 : ℝ) ^ 2 * (4 * (a * chi4XVar t) ^ 2 - 4 * (a * chi4XVar t)))
        (16 * (a * chi4XVar u) ^ 2 - 8 * (a * chi4XVar u)) u :=
      ((((hz.pow 2).const_mul 4).sub (hz.const_mul 4)).const_mul ((-1 : ℝ) ^ 2)).congr_deriv (by norm_num; ring)
    exact ((h1.mul hex).const_mul c).congr_deriv (by dsimp only [c, a]; ring)
  · unfold chi4RTerm; simp only [polyaEPoly]
    have h1 : HasDerivAt (fun t => (-1 : ℝ) ^ 3 *
          (8 * (a * chi4XVar t) ^ 3 - 24 * (a * chi4XVar t) ^ 2 + 8 * (a * chi4XVar t)))
        (-(48 * (a * chi4XVar u) ^ 3 - 96 * (a * chi4XVar u) ^ 2 + 16 * (a * chi4XVar u))) u :=
      (((((hz.pow 3).const_mul 8).sub ((hz.pow 2).const_mul 24)).add (hz.const_mul 8)).const_mul
        ((-1 : ℝ) ^ 3)).congr_deriv (by norm_num; ring)
    exact ((h1.mul hex).const_mul c).congr_deriv (by dsimp only [c, a]; ring)

private theorem summable_exp_neg_chi4AShift {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * chi4AShift k)) := by
  have hgeo : Summable (fun k : ℕ => (Real.exp (-16 * c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    (hgeo.mul_left (Real.exp (-8 * c)))
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h2 := (chi4AShift_props k).2.1; nlinarith

private theorem polyaEPoly_abs_le_16_pow4 (j : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    |polyaEPoly j z| ≤ 16 * z ^ 4 := by
  have hz2 : z ≤ z ^ 2 := by nlinarith
  have hz3 : z ^ 2 ≤ z ^ 3 := by nlinarith
  have hz4 : z ^ 3 ≤ z ^ 4 := by nlinarith
  match j with
  | 0 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  | 1 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  | 2 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  | 3 => simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  | _ + 4 =>
    simp only [polyaEPoly]; rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (z - 1)]
    · -- `16 z^4 - 96 z^3 + 112 z^2 - 16 z ≤ 16 z^4`? For `z ≥ 1`, check `-96 z^3 + 112 z^2 - 16 z = -16 z (6 z^2 - 7 z + 1) = -16 z (6z - 1)(z - 1) ≤ 0`!
      nlinarith [mul_nonneg (show 0 ≤ 6 * z - 1 by linarith) (show 0 ≤ z - 1 by linarith)]

private theorem chi4RTerm_local_bound (j : ℕ) {u₀ : ℝ} (hu₀ : -(1 / 10 : ℝ) < u₀) :
    ∃ (r c₀ M : ℝ), 0 < r ∧ 0 < c₀ ∧ 0 ≤ M ∧
      (∀ u ∈ Metric.ball u₀ r, -(1 / 10 : ℝ) < u) ∧
      (∀ (k : ℕ) (u : ℝ), u ∈ Metric.ball u₀ r → ‖chi4RTerm j k u‖ ≤ M * Real.exp (-c₀ * chi4AShift k)) := by
  let r : ℝ := (u₀ + 1 / 10) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hball : ∀ u ∈ Metric.ball u₀ r, -(1 / 10 : ℝ) < u := fun u hu => by
    have hd : |u - u₀| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    dsimp only [r] at hd; linarith [(abs_lt.mp hd).1]
  refine ⟨r, 2 / 5, 32 * ((3 : ℝ) ^ 5 * (Nat.factorial 5 : ℝ)), hr, by norm_num, by positivity, hball, fun k u hu => ?_⟩
  have hx : 3 / 5 < chi4XVar u := chi4XVar_gt_three_fifths (hball u hu)
  have ha := chi4AShift_props k
  set z := chi4AShift k * chi4XVar u
  have hz1 : 1 ≤ z := by dsimp only [z]; nlinarith
  have hm_le : ((2 * k + 3 : ℕ) : ℝ) ≤ 2 * z := by dsimp only [z]; nlinarith
  have hsplit : Real.exp (-z) = Real.exp (-(z / 3)) * Real.exp (-(2 * z / 3)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(2 * z / 3)) ≤ Real.exp (-(2 / 5 : ℝ) * chi4AShift k) :=
    Real.exp_le_exp.mpr (by dsimp only [z]; nlinarith)
  unfold chi4RTerm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
    one_pow, one_pow, one_mul, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
  calc ((2 * k + 3 : ℕ) : ℝ) * (|polyaEPoly j z| * Real.exp (-z))
      ≤ (2 * z) * ((16 * z ^ 4) * Real.exp (-z)) :=
        mul_le_mul hm_le (mul_le_mul_of_nonneg_right (polyaEPoly_abs_le_16_pow4 j hz1) (Real.exp_pos _).le)
          (by positivity) (by linarith)
    _ = 32 * (z ^ 5 * Real.exp (-(z / 3))) * Real.exp (-(2 * z / 3)) := by rw [hsplit]; ring
    _ ≤ 32 * ((3 : ℝ) ^ 5 * (Nat.factorial 5 : ℝ)) * Real.exp (-(2 / 5 : ℝ) * chi4AShift k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_third_le 5 (by linarith)) (by norm_num))
          hexp2 (Real.exp_pos _).le (by positivity)

private theorem chi4RSeries_hasDerivAt {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    HasDerivAt (chi4RSeries 0) (chi4RSeries 1 u) u ∧
    HasDerivAt (chi4RSeries 1) (chi4RSeries 2 u) u ∧
    HasDerivAt (chi4RSeries 2) (chi4RSeries 3 u) u ∧
    HasDerivAt (chi4RSeries 3) (chi4RSeries 4 u) u := by
  have hsum : ∀ j : ℕ, Summable (fun k => chi4RTerm j k u) := fun j => by
    obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := chi4RTerm_local_bound j hu
    exact Summable.of_norm_bounded ((summable_exp_neg_chi4AShift hc₀).mul_left M)
      (fun k => hbd k u (Metric.mem_ball_self hr))
  have hstep : ∀ j : ℕ, (∀ k v, HasDerivAt (chi4RTerm j k) (chi4RTerm (j + 1) k v) v) →
      HasDerivAt (chi4RSeries j) (chi4RSeries (j + 1) u) u := fun j hd => by
    obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := chi4RTerm_local_bound (j + 1) hu
    exact hasDerivAt_tsum_of_isPreconnected ((summable_exp_neg_chi4AShift hc₀).mul_left M)
      Metric.isOpen_ball (convex_ball u r).isPreconnected
      (fun k v _ => hd k v) hbd (Metric.mem_ball_self hr) (hsum j) (Metric.mem_ball_self hr)
  exact ⟨hstep 0 fun k v => (hasDerivAt_chi4RTerm k v).1,
    hstep 1 fun k v => (hasDerivAt_chi4RTerm k v).2.1,
    hstep 2 fun k v => (hasDerivAt_chi4RTerm k v).2.2.1,
    hstep 3 fun k v => (hasDerivAt_chi4RTerm k v).2.2.2⟩

-- ============================================================================
-- SECTION 3: ELEMENTARY EXPONENTIAL BOUNDS & ZERO-BOX `L''''(u) ≤ 0` PROOF
-- ============================================================================

private theorem exp_two_ge_738 : (738 / 100 : ℝ) ≤ Real.exp 2 := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hs
  norm_num at hs; linarith

private theorem exp_6283_ge_500 : (500 : ℝ) ≤ Real.exp (6283 / 1000 : ℝ) := by
  have h1 : (1283 / 1000 : ℝ) ≤ Real.exp (283 / 1000 : ℝ) := by linarith [Real.add_one_le_exp (283 / 1000 : ℝ)]
  have h3 : (738 / 100 : ℝ) ^ 3 ≤ Real.exp 6 := by
    rw [show (6 : ℝ) = ((3 : ℕ) : ℝ) * 2 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_two_ge_738 3
  rw [show (6283 / 1000 : ℝ) = 6 + 283 / 1000 by norm_num, Real.exp_add]
  have hprod := mul_le_mul h3 h1 (by norm_num) (by positivity); norm_num at hprod; linarith

private theorem exp_48_ge_100 : (100 : ℝ) ≤ Real.exp (48 / 10 : ℝ) := by
  have h1 : (212 / 100 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs; linarith
  have h2 : (738 / 100 : ℝ) ^ 2 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = ((2 : ℕ) : ℝ) * 2 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_two_ge_738 2
  rw [show (48 / 10 : ℝ) = 4 + 4 / 5 by norm_num, Real.exp_add]
  have hprod := mul_le_mul h2 h1 (by norm_num) (by positivity); norm_num at hprod; linarith

private theorem exp_16_ge_85e5 : (8500000 : ℝ) ≤ Real.exp 16 := by
  rw [show (16 : ℝ) = ((8 : ℕ) : ℝ) * 2 by norm_num, Real.exp_natCast_mul]
  have h := pow_le_pow_left₀ (by norm_num) exp_two_ge_738 8; norm_num at h; linarith

private theorem pow_mul_exp_neg_antitone (d : ℕ) {a z : ℝ} (hda : (d : ℝ) ≤ a) (haz : a ≤ z) :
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

private theorem chi4_one_add_R_pos {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    0 < 1 + chi4RSeries 0 u ∧ 0 < chi4Phi u := by
  have hx : 3 / 5 < chi4XVar u := chi4XVar_gt_three_fifths hu
  have hsum : Summable (fun k => chi4RTerm 0 k u) := by
    obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := chi4RTerm_local_bound 0 hu
    exact Summable.of_norm_bounded ((summable_exp_neg_chi4AShift hc₀).mul_left M) (fun k => hbd k u (Metric.mem_ball_self hr))
  have hterm_le : ∀ k : ℕ, ‖chi4RTerm 0 k u‖ ≤ 3 * Real.exp (-(48 / 10 : ℝ)) * (Real.exp (-8)) ^ k := fun k => by
    unfold chi4RTerm; simp only [polyaEPoly]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
      one_pow, one_pow, one_mul, one_mul, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    have ha := (chi4AShift_props k).2.1
    have hlin : ((2 * k + 3 : ℕ) : ℝ) ≤ 3 * Real.exp (k : ℝ) := by
      have := Real.add_one_le_exp (k : ℝ); push_cast; nlinarith
    have hexp_le : Real.exp (-(chi4AShift k * chi4XVar u)) ≤ Real.exp (-(48 / 10 : ℝ)) * Real.exp (-9 * (k : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc ((2 * k + 3 : ℕ) : ℝ) * Real.exp (-(chi4AShift k * chi4XVar u))
        ≤ (3 * Real.exp (k : ℝ)) * (Real.exp (-(48 / 10 : ℝ)) * Real.exp (-9 * (k : ℝ))) :=
          mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
      _ = 3 * Real.exp (-(48 / 10 : ℝ)) * (Real.exp (-8)) ^ k := by
          rw [← Real.exp_natCast_mul, show (3 * Real.exp (k : ℝ)) * (Real.exp (-(48 / 10 : ℝ)) * Real.exp (-9 * (k : ℝ))) =
            3 * Real.exp (-(48 / 10 : ℝ)) * (Real.exp (k : ℝ) * Real.exp (-9 * (k : ℝ))) by ring, ← Real.exp_add]
          congr 2; ring
  have hgeo8 : Summable (fun k : ℕ => (Real.exp (-8)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hR_le : |chi4RSeries 0 u| ≤ 3 * Real.exp (-(48 / 10 : ℝ)) / (1 - Real.exp (-8)) := by
    unfold chi4RSeries; rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ((Summable.tsum_le_tsum hterm_le hsum.norm (hgeo8.mul_left _)).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)), ← div_eq_mul_inv]
  have he48 : Real.exp (-(48 / 10 : ℝ)) ≤ 1 / 100 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_48_ge_100
  have he8 : Real.exp (-8) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (8 : ℝ)])
  have hR_lt : |chi4RSeries 0 u| ≤ 1 / 10 := by
    have h1 : 3 * Real.exp (-(48 / 10 : ℝ)) / (1 - Real.exp (-8)) ≤ (3 * (1 / 100)) / (1 - 1 / 2) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
    linarith [hR_le, h1]
  have h1R : 0 < 1 + chi4RSeries 0 u := by linarith [(abs_le.mp hR_lt).1]
  exact ⟨h1R, by rw [chi4Phi_eq_T0_mul_one_add_R]; exact mul_pos (by unfold chi4T0; positivity) h1R⟩

private theorem hasDerivAt_log_chi4Phi_chain {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    HasDerivAt chi4Phi (chi4PhiDeriv u) u ∧
    HasDerivAt (fun t => Real.log (chi4Phi t)) ((3 / 2 : ℝ) - 2 * chi4XVar u + chi4RSeries 1 u / (1 + chi4RSeries 0 u)) u ∧
    HasDerivAt (deriv (fun t => Real.log (chi4Phi t))) (iteratedDeriv 2 (fun t => Real.log (chi4Phi t)) u) u ∧
    HasDerivAt (iteratedDeriv 2 (fun t => Real.log (chi4Phi t))) (iteratedDeriv 3 (fun t => Real.log (chi4Phi t)) u) u ∧
    HasDerivAt (iteratedDeriv 3 (fun t => Real.log (chi4Phi t))) (-16 * chi4XVar u + chi4Log1RDeriv4 u) u := by
  let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
  let L1d1 : ℝ → ℝ := fun t => (3 / 2 : ℝ) - 2 * chi4XVar t
  let L1d2 : ℝ → ℝ := fun t => -4 * chi4XVar t
  let L1d3 : ℝ → ℝ := fun t => -8 * chi4XVar t
  let D1 : ℝ → ℝ := fun t => chi4RSeries 1 t / (1 + chi4RSeries 0 t)
  let D2 : ℝ → ℝ := fun t => (chi4RSeries 2 t * (1 + chi4RSeries 0 t) - chi4RSeries 1 t ^ 2) /
    (1 + chi4RSeries 0 t) ^ 2
  let D3 : ℝ → ℝ := fun t => chi4RSeries 3 t / (1 + chi4RSeries 0 t) -
    3 * chi4RSeries 2 t * chi4RSeries 1 t / (1 + chi4RSeries 0 t) ^ 2 +
    2 * chi4RSeries 1 t ^ 3 / (1 + chi4RSeries 0 t) ^ 3
  have hT0_d : ∀ t : ℝ, HasDerivAt chi4T0 (chi4T0 t * ((3 / 2 : ℝ) - 2 * chi4XVar t)) t := fun t => by
    unfold chi4T0
    have h1 : HasDerivAt (fun s => (3 / 2 : ℝ) * s) (3 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
    have h2 := (h1.exp.const_mul 4).mul (hasDerivAt_chi4XVar t).neg.exp
    refine h2.congr_deriv ?_; simp only [Pi.neg_apply]; ring
  have hPhi_d : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt chi4Phi (chi4PhiDeriv t) t := fun t ht => by
    have heq : chi4Phi = fun s => chi4T0 s * (1 + chi4RSeries 0 s) := funext chi4Phi_eq_T0_mul_one_add_R
    rw [heq]
    have hR1 := (chi4RSeries_hasDerivAt ht).1
    refine ((hT0_d t).mul (hR1.const_add 1)).congr_deriv ?_
    unfold chi4PhiDeriv; ring
  have hL_d1 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt L (L1d1 t + D1 t) t := fun t ht => by
    have ⟨h1R, hPhi⟩ := chi4_one_add_R_pos ht
    have hT0_pos : 0 < chi4T0 t := by unfold chi4T0; positivity
    refine ((hPhi_d t ht).log hPhi.ne').congr_deriv ?_
    rw [chi4Phi_eq_T0_mul_one_add_R]
    unfold chi4PhiDeriv; dsimp only [L1d1, D1]
    field_simp [hT0_pos.ne', h1R.ne']
  have hL_d2 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt (deriv L) (L1d2 t + D2 t) t := fun t ht => by
    have h1R := (chi4_one_add_R_pos ht).1
    have ⟨hR1, hR2, _, _⟩ := chi4RSeries_hasDerivAt ht
    have heq : ∀ᶠ s in 𝓝 t, deriv L s = L1d1 s + D1 s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact (hL_d1 s hs).deriv
    have h1 : HasDerivAt L1d1 (L1d2 t) t := by
      refine ((hasDerivAt_const t (3 / 2 : ℝ)).sub ((hasDerivAt_chi4XVar t).const_mul 2)).congr_deriv ?_
      dsimp only [L1d2]; ring
    have h2 : HasDerivAt D1 (D2 t) t := (hR2.div (hR1.const_add 1) h1R.ne').congr_deriv (by dsimp only [D2]; ring)
    exact (h1.add h2).congr_of_eventuallyEq heq
  have hL_d3 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt (deriv (deriv L)) (L1d3 t + D3 t) t := fun t ht => by
    have h1R := (chi4_one_add_R_pos ht).1
    have ⟨hR1, hR2, hR3, _⟩ := chi4RSeries_hasDerivAt ht
    have heq : ∀ᶠ s in 𝓝 t, deriv (deriv L) s = L1d2 s + D2 s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact (hL_d2 s hs).deriv
    have h1 : HasDerivAt L1d2 (L1d3 t) t :=
      ((hasDerivAt_chi4XVar t).const_mul (-4)).congr_deriv (by dsimp only [L1d3]; ring)
    have h2 : HasDerivAt D2 (D3 t) t := by
      have hnum := (hR3.mul (hR1.const_add 1)).sub (hR2.pow 2)
      refine (hnum.div ((hR1.const_add 1).pow 2) (pow_ne_zero 2 h1R.ne')).congr_deriv ?_
      dsimp only [D3]; simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp [h1R.ne']; ring
    exact (h1.add h2).congr_of_eventuallyEq heq
  have h1R := (chi4_one_add_R_pos hu).1
  have ⟨hR1, hR2, hR3, hR4⟩ := chi4RSeries_hasDerivAt hu
  have heq3 : ∀ᶠ s in 𝓝 u, iteratedDeriv 3 L s = L1d3 s + D3 s := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    exact (hL_d3 s hs).deriv
  have h1 : HasDerivAt L1d3 (-16 * chi4XVar u) u :=
    ((hasDerivAt_chi4XVar u).const_mul (-8)).congr_deriv (by ring)
  have h2 : HasDerivAt D3 (chi4Log1RDeriv4 u) u := by
    have ht1 := hR4.div (hR1.const_add 1) h1R.ne'
    have ht2 := ((hR3.const_mul 3).mul hR2).div ((hR1.const_add 1).pow 2) (pow_ne_zero 2 h1R.ne')
    have ht3 := ((hR2.pow 3).const_mul 2).div ((hR1.const_add 1).pow 3) (pow_ne_zero 3 h1R.ne')
    refine ((ht1.sub ht2).add ht3).congr_deriv ?_
    unfold chi4Log1RDeriv4; simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp [h1R.ne']; ring
  have hd2_eq : iteratedDeriv 2 L = deriv (deriv L) := by
    ext s; rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd2_u : HasDerivAt (deriv L) (iteratedDeriv 2 L u) u := by
    rw [hd2_eq, (hL_d2 u hu).deriv]; exact hL_d2 u hu
  have hd3_u : HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L u) u := by
    rw [hd2_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, (hL_d3 u hu).deriv]
    exact hL_d3 u hu
  exact ⟨hPhi_d u hu, hL_d1 u hu, hd2_u, hd3_u, (h1.add h2).congr_of_eventuallyEq heq3⟩

private theorem log_chi4Phi_odd_derivs_zero :
    deriv (fun t => Real.log (chi4Phi t)) 0 = 0 ∧
    iteratedDeriv 3 (fun t => Real.log (chi4Phi t)) 0 = 0 := by
  let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
  have hL_even : ∀ t : ℝ, L (-t) = L t := fun t => by dsimp only [L]; rw [chi4Phi_even]
  have h_d1_odd : ∀ t : ℝ, -(1 / 10 : ℝ) < t → t < 1 / 10 → deriv L (-t) = -deriv L t := fun t hlo hhi => by
    have hd_neg := (hasDerivAt_log_chi4Phi_chain (by linarith : -(1 / 10 : ℝ) < -t)).2.1
    have hcomp := (hd_neg.comp t (hasDerivAt_neg t)).congr_of_eventuallyEq (Eventually.of_forall fun s => (hL_even s).symm)
    have hd_t := (hasDerivAt_log_chi4Phi_chain hlo).2.1
    linarith [hcomp.unique hd_t, hd_neg.deriv, hd_t.deriv]
  have hd1_0 : deriv L 0 = 0 := by have h := h_d1_odd 0 (by norm_num) (by norm_num); rw [neg_zero] at h; linarith
  have h_d2_even : ∀ t : ℝ, -(1 / 10 : ℝ) < t → t < 1 / 10 → iteratedDeriv 2 L (-t) = iteratedDeriv 2 L t := fun t hlo hhi => by
    have hd_neg := (hasDerivAt_log_chi4Phi_chain (by linarith : -(1 / 10 : ℝ) < -t)).2.2.1
    have hcomp := hd_neg.comp t (hasDerivAt_neg t)
    have heq : (fun s => -deriv L s) =ᶠ[𝓝 t] (deriv L ∘ Neg.neg) := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with s hs; exact (h_d1_odd s hs.1 hs.2).symm
    linarith [(hcomp.congr_of_eventuallyEq heq).unique ((hasDerivAt_log_chi4Phi_chain hlo).2.2.1).neg]
  have hd3_0 : iteratedDeriv 3 L 0 = 0 := by
    have hd_0 := (hasDerivAt_log_chi4Phi_chain (by norm_num : -(1 / 10 : ℝ) < 0)).2.2.2.1
    have hd_0' : HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L 0) (-0) := by simpa only [neg_zero] using hd_0
    have hcomp := hd_0'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have heq : iteratedDeriv 2 L =ᶠ[𝓝 (0 : ℝ)] (iteratedDeriv 2 L ∘ Neg.neg) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 10 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 10)] with s hs
      exact (h_d2_even s hs.1 hs.2).symm
    linarith [(hcomp.congr_of_eventuallyEq heq).unique hd_0]
  exact ⟨hd1_0, hd3_0⟩

private theorem chi4_tail_ge2_core (j d : ℕ) (B C : ℝ) (hd : (d + 1 : ℕ) ≤ 16)
    (hB : 0 ≤ B) (hE : ∀ z : ℝ, 1 ≤ z → |polyaEPoly j z| ≤ B * z ^ d)
    (hnum : (2 * B) * ((8 / 7 : ℝ) ^ (d + 1) * ((16 : ℝ) ^ (d + 1) * (1 / 8500000))) * (1 / 9 : ℝ) ≤ (3 / 4 : ℝ) * C)
    {u : ℝ} (hu : 0 ≤ u) :
    (∑' k : ℕ, ‖chi4RTerm j (k + 1) u‖) ≤ C := by
  have hx : (785 / 1000 : ℝ) < chi4XVar u := by
    unfold chi4XVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  have hgeo4 : Summable (fun k : ℕ => ((1 / 4 : ℝ)) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h94 : Real.exp (-(9 / 4 : ℝ)) ≤ 1 / 9 := by
    rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
    have hq : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    rw [show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, Real.exp_add]
    have hprod := mul_le_mul exp_two_ge_738 hq (by norm_num) (by positivity)
    norm_num at hprod; linarith
  have h32 : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 4 := by
    rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs; linarith
  have he16 : Real.exp (-16) ≤ 1 / 8500000 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_16_ge_85e5
  have hterm_le : ∀ k : ℕ, ‖chi4RTerm j (k + 1) u‖ ≤ ((3 / 4 : ℝ) * C) * ((1 / 4 : ℝ)) ^ k := fun k => by
    set a := chi4AShift (k + 1)
    set z := a * chi4XVar u
    have ha_ge : 24 + 20 * (k : ℝ) ≤ a := by
      unfold a chi4AShift; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hz18 : (188 / 10 : ℝ) ≤ z := by dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hm_le : ((2 * (k + 1) + 3 : ℕ) : ℝ) ≤ 2 * z := by
      have hm_a : ((2 * (k + 1) + 3 : ℕ) : ℝ) ≤ a := (chi4AShift_props (k + 1)).2.2
      dsimp only [z]; nlinarith
    have hsplit : Real.exp (-z) = Real.exp (-(7 * z / 8)) * Real.exp (-(z / 8)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hw_pow : (7 * z / 8) ^ (d + 1) * Real.exp (-(7 * z / 8)) ≤ (16 : ℝ) ^ (d + 1) * Real.exp (-16) :=
      pow_mul_exp_neg_antitone (d + 1) (by exact_mod_cast hd) (by linarith)
    have hz_pow : z ^ (d + 1) * Real.exp (-(7 * z / 8)) ≤
        (8 / 7 : ℝ) ^ (d + 1) * ((16 : ℝ) ^ (d + 1) * (1 / 8500000)) := by
      have hconv : z ^ (d + 1) * Real.exp (-(7 * z / 8)) =
          (8 / 7 : ℝ) ^ (d + 1) * ((7 * z / 8) ^ (d + 1) * Real.exp (-(7 * z / 8))) := by
        calc z ^ (d + 1) * Real.exp (-(7 * z / 8))
            = ((8 / 7 : ℝ) * (7 * z / 8)) ^ (d + 1) * Real.exp (-(7 * z / 8)) := by congr 2; ring
          _ = (8 / 7 : ℝ) ^ (d + 1) * ((7 * z / 8) ^ (d + 1) * Real.exp (-(7 * z / 8))) := by rw [mul_pow, mul_assoc]
      rw [hconv]
      exact mul_le_mul_of_nonneg_left
        (hw_pow.trans (mul_le_mul_of_nonneg_left he16 (by positivity))) (by positivity)
    have hexp_tail : Real.exp (-(z / 8)) ≤ (1 / 9 : ℝ) * ((1 / 4 : ℝ)) ^ k := by
      have h1 : Real.exp (-(z / 8)) ≤ Real.exp (-(9 / 4 : ℝ)) * Real.exp (-(3 / 2 : ℝ) * (k : ℝ)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; dsimp only [z]; nlinarith
      have hpow_k : Real.exp (-(3 / 2 : ℝ) * (k : ℝ)) ≤ ((1 / 4 : ℝ)) ^ k := by
        rw [mul_comm, Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le h32 k
      exact h1.trans (mul_le_mul h94 hpow_k (Real.exp_pos _).le (by norm_num))
    unfold chi4RTerm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
      one_pow, one_pow, one_mul, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc ((2 * (k + 1) + 3 : ℕ) : ℝ) * (|polyaEPoly j z| * Real.exp (-z))
        ≤ (2 * z) * ((B * z ^ d) * Real.exp (-z)) :=
          mul_le_mul hm_le (mul_le_mul_of_nonneg_right (hE z (by linarith)) (Real.exp_pos _).le)
            (by positivity) (by linarith)
      _ = (2 * B) * (z ^ (d + 1) * Real.exp (-(7 * z / 8))) * Real.exp (-(z / 8)) := by
          rw [hsplit, pow_succ]; ring
      _ ≤ (2 * B) * ((8 / 7 : ℝ) ^ (d + 1) * ((16 : ℝ) ^ (d + 1) * (1 / 8500000))) *
            ((1 / 9 : ℝ) * ((1 / 4 : ℝ)) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_pow (by positivity)) hexp_tail (Real.exp_pos _).le (by positivity)
      _ = ((2 * B) * ((8 / 7 : ℝ) ^ (d + 1) * ((16 : ℝ) ^ (d + 1) * (1 / 8500000))) * (1 / 9 : ℝ)) *
            ((1 / 4 : ℝ)) ^ k := by ring
      _ ≤ ((3 / 4 : ℝ) * C) * ((1 / 4 : ℝ)) ^ k := mul_le_mul_of_nonneg_right hnum (by positivity)
  have hsum_tail : Summable (fun k : ℕ => ‖chi4RTerm j (k + 1) u‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hgeo4.mul_left ((3 / 4 : ℝ) * C))
  refine (Summable.tsum_le_tsum hterm_le hsum_tail (hgeo4.mul_left ((3 / 4 : ℝ) * C))).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  linarith

private theorem chi4_tail_ge2_bounds (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∑' k : ℕ, ‖chi4RTerm j (k + 1) u‖) ≤ (12 / 10 : ℝ) :=
  chi4_tail_ge2_core j 4 16 (12 / 10) (by norm_num) (by norm_num)
    (fun z hz => polyaEPoly_abs_le_16_pow4 j hz) (by norm_num) hu

private theorem chi4_tail_ge2_tight_small {j : ℕ} (hj : j ≤ 3) {u : ℝ} (hu : 0 ≤ u) :
    (∑' k : ℕ, ‖chi4RTerm j (k + 1) u‖) ≤ (4 / 100 : ℝ) := by
  refine chi4_tail_ge2_core j 3 8 (4 / 100) (by norm_num) (by norm_num) (fun z hz => ?_) (by norm_num) hu
  have hz2 : z ≤ z ^ 2 := by nlinarith
  have hz3 : z ^ 2 ≤ z ^ 3 := by nlinarith
  rcases j with _ | _ | _ | _ | j'
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z - 1)]
  · linarith

private theorem chi4_R_deriv_bounds {u : ℝ} (hu : 0 ≤ u) :
    |chi4RSeries 0 u| ≤ 1 / 20 ∧ |chi4RSeries 1 u| ≤ 12 / 100 ∧
    |chi4RSeries 2 u| ≤ 1 ∧ |chi4RSeries 3 u| ≤ 12 ∧ chi4RSeries 4 u ≤ 12 / 10 := by
  have hu_gt : -(1 / 10 : ℝ) < u := by linarith
  have hx : (31415 / 40000 : ℝ) < chi4XVar u := by
    unfold chi4XVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  set t : ℝ := 8 * chi4XVar u
  have ht_ge : (6283 / 1000 : ℝ) ≤ t := by dsimp only [t]; linarith
  have he6283 : Real.exp (-(6283 / 1000 : ℝ)) ≤ 1 / 500 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_6283_ge_500
  have he_t : Real.exp (-t) ≤ 1 / 500 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (exp_6283_ge_500.trans (Real.exp_le_exp.mpr ht_ge))
  have ht_pow_le : ∀ d : ℕ, d ≤ 3 → t ^ d * Real.exp (-t) ≤ (6283 / 1000 : ℝ) ^ d * (1 / 500) := fun d hd => by
    have hda : (d : ℝ) ≤ 6283 / 1000 := by
      have hd3 : (d : ℝ) ≤ 3 := by exact_mod_cast hd
      linarith
    exact (pow_mul_exp_neg_antitone d hda ht_ge).trans (mul_le_mul_of_nonneg_left he6283 (by positivity))
  have hsum_j : ∀ j : ℕ, Summable (fun k => chi4RTerm j k u) := fun j => by
    obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := chi4RTerm_local_bound j hu_gt
    exact Summable.of_norm_bounded ((summable_exp_neg_chi4AShift hc₀).mul_left M)
      (fun k => hbd k u (Metric.mem_ball_self hr))
  have hsplit_R : ∀ j : ℕ, chi4RSeries j u = chi4RTerm j 0 u + ∑' k : ℕ, chi4RTerm j (k + 1) u := fun j =>
    (hsum_j j).tsum_eq_zero_add
  have ha0 : chi4AShift 0 = 8 := by unfold chi4AShift; norm_num
  have hR_tail_abs : ∀ j : ℕ, |∑' k : ℕ, chi4RTerm j (k + 1) u| ≤ ∑' k : ℕ, ‖chi4RTerm j (k + 1) u‖ := fun j => by
    rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (((summable_nat_add_iff 1).mpr (hsum_j j)).norm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsplit_R 0]
    have ht0 : |chi4RTerm 0 0 u| ≤ 3 / 500 := by
      unfold chi4RTerm polyaEPoly; rw [ha0]
      simp only [zero_add, pow_one, pow_zero, mul_zero, Nat.cast_ofNat, one_mul]
      rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (Real.exp_pos _)]
      change 3 * Real.exp (-t) ≤ 3 / 500; linarith
    exact (abs_add_le _ _).trans (by linarith [hR_tail_abs 0, chi4_tail_ge2_tight_small (j := 0) (by norm_num) hu])
  · rw [hsplit_R 1]
    have ht1 : |chi4RTerm 1 0 u| ≤ 8 / 100 := by
      unfold chi4RTerm polyaEPoly; rw [ha0]; simp only [zero_add, pow_one, mul_zero, Nat.cast_ofNat]
      have harg : -1 * 3 * (-1 * (2 * (8 * chi4XVar u)) * Real.exp (-(8 * chi4XVar u))) =
          6 * (t * Real.exp (-t)) := by dsimp only [t]; ring
      rw [harg, abs_of_nonneg (by dsimp only [t]; positivity)]
      have hp1 := ht_pow_le 1 (by norm_num); simp only [pow_one] at hp1; nlinarith
    exact (abs_add_le _ _).trans (by linarith [hR_tail_abs 1, chi4_tail_ge2_tight_small (j := 1) (by norm_num) hu])
  · rw [hsplit_R 2]
    have ht2 : |chi4RTerm 2 0 u| ≤ 95 / 100 := by
      unfold chi4RTerm polyaEPoly; rw [ha0]; simp only [zero_add, pow_one, mul_zero, Nat.cast_ofNat]
      have harg : -1 * 3 * ((-1 : ℝ) ^ 2 * (4 * (8 * chi4XVar u) ^ 2 - 4 * (8 * chi4XVar u)) *
          Real.exp (-(8 * chi4XVar u))) = -(12 * (t ^ 2 - t) * Real.exp (-t)) := by dsimp only [t]; ring
      rw [harg, abs_neg, abs_of_nonneg (mul_nonneg (by nlinarith) (Real.exp_pos _).le)]
      have hp2 := ht_pow_le 2 (by norm_num)
      have hle : 12 * (t ^ 2 - t) * Real.exp (-t) ≤ 12 * (t ^ 2 * Real.exp (-t)) := by nlinarith [Real.exp_pos (-t)]
      nlinarith
    exact (abs_add_le _ _).trans (by linarith [hR_tail_abs 2, chi4_tail_ge2_tight_small (j := 2) (by norm_num) hu])
  · rw [hsplit_R 3]
    have ht3 : |chi4RTerm 3 0 u| ≤ 1195 / 100 := by
      unfold chi4RTerm polyaEPoly; rw [ha0]; simp only [zero_add, pow_one, mul_zero, Nat.cast_ofNat]
      have harg : -1 * 3 * ((-1 : ℝ) ^ 3 * (8 * (8 * chi4XVar u) ^ 3 - 24 * (8 * chi4XVar u) ^ 2 +
          8 * (8 * chi4XVar u)) * Real.exp (-(8 * chi4XVar u))) =
          24 * (t ^ 3 - 3 * t ^ 2 + t) * Real.exp (-t) := by dsimp only [t]; ring
      rw [harg, abs_of_nonneg (mul_nonneg (by nlinarith) (Real.exp_pos _).le)]
      have hp3 := ht_pow_le 3 (by norm_num)
      have hquad : 24 * (t ^ 3 - 3 * t ^ 2 + t) ≤ 24 * t ^ 3 := by nlinarith
      have hle : 24 * (t ^ 3 - 3 * t ^ 2 + t) * Real.exp (-t) ≤ 24 * (t ^ 3 * Real.exp (-t)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le
      nlinarith
    exact (abs_add_le _ _).trans (by linarith [hR_tail_abs 3, chi4_tail_ge2_tight_small (j := 3) (by norm_num) hu])
  · rw [hsplit_R 4]
    have ht4_neg : chi4RTerm 4 0 u ≤ 0 := by
      unfold chi4RTerm polyaEPoly; rw [ha0]; simp only [zero_add, pow_one, mul_zero, Nat.cast_ofNat]
      have harg : -1 * 3 * ((-1 : ℝ) ^ 4 * (16 * (8 * chi4XVar u) ^ 4 - 96 * (8 * chi4XVar u) ^ 3 +
          112 * (8 * chi4XVar u) ^ 2 - 16 * (8 * chi4XVar u)) * Real.exp (-(8 * chi4XVar u))) =
          -(48 * t * (t ^ 2 * (t - 6) + (7 * t - 1)) * Real.exp (-t)) := by dsimp only [t]; ring
      rw [harg]
      have hfac_nn : 0 ≤ 48 * t * (t ^ 2 * (t - 6) + (7 * t - 1)) * Real.exp (-t) :=
        mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (Real.exp_pos _).le
      linarith
    linarith [le_abs_self (∑' k : ℕ, chi4RTerm 4 (k + 1) u), hR_tail_abs 4, chi4_tail_ge2_bounds 4 hu]

/-- **`GRH7b.1` (One-Shot Zero-Box Analytic Proof of `L_{χ_{-4}}''''(u) ≤ 0` for ALL `u ≥ 0`):**
    Because `t = 8 x(u) ≥ 2π > 6.283 > 6`, the leading `k = 1` perturbation
    `(-3 e^{-8x})'''' = -3 E_4(8x) e^{-8x}` is strictly negative on ALL `u ≥ 0`, leaving
    `L''''(u) ≤ -3.88 < 0` in ONE elementary analytic pass with ZERO subinterval boxes! -/
theorem logChi4Phi_deriv4_nonpos {u : ℝ} (hu : 0 ≤ u) :
    -16 * chi4XVar u + chi4Log1RDeriv4 u ≤ 0 := by
  have hx : (31415 / 40000 : ℝ) < chi4XVar u := by
    unfold chi4XVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  obtain ⟨hR0_abs, hR1_abs, hR2_abs, hR3_abs, hR4_le⟩ := chi4_R_deriv_bounds hu
  have h1R_ge : (9 / 10 : ℝ) ≤ 1 + chi4RSeries 0 u := by linarith [(abs_le.mp hR0_abs).1]
  -- Combine all terms of `-16 x + chi4Log1RDeriv4 u`!
  unfold chi4Log1RDeriv4
  set R := chi4RSeries 0 u; set R1 := chi4RSeries 1 u; set R2 := chi4RSeries 2 u
  set R3 := chi4RSeries 3 u; set R4 := chi4RSeries 4 u
  have h1R_pos : 0 < 1 + R := by linarith
  have ht1 : R4 / (1 + R) ≤ (12 / 10 : ℝ) / (9 / 10) := by
    by_cases hR4_nn : 0 ≤ R4
    · exact div_le_div₀ (by norm_num) hR4_le (by norm_num) h1R_ge
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hR4_nn) h1R_pos.le).trans (by norm_num)
  have ht2 : -(4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R) ^ 2 ≤ (4 * 12 * (12 / 100 : ℝ)) / (9 / 10 : ℝ) ^ 2 := by
    have hnum : -(4 * R3 * R1 + 3 * R2 ^ 2) ≤ 4 * 12 * (12 / 100 : ℝ) := by
      have hprod : -(4 * R3 * R1) ≤ 4 * |R3| * |R1| := by
        have := neg_abs_le (R3 * R1); rw [abs_mul] at this; linarith
      have hmul : |R3| * |R1| ≤ 12 * (12 / 100 : ℝ) := mul_le_mul hR3_abs hR1_abs (abs_nonneg _) (by norm_num)
      nlinarith [sq_nonneg R2]
    calc -(4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R) ^ 2
        ≤ (4 * 12 * (12 / 100 : ℝ)) / (1 + R) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ (4 * 12 * (12 / 100 : ℝ)) / (9 / 10 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) h1R_ge 2)
  have ht3 : 12 * R2 * R1 ^ 2 / (1 + R) ^ 3 ≤ (12 * 1 * (12 / 100 : ℝ) ^ 2) / (9 / 10 : ℝ) ^ 3 := by
    have hnum : 12 * R2 * R1 ^ 2 ≤ 12 * 1 * (12 / 100 : ℝ) ^ 2 := by
      have hR1sq : R1 ^ 2 ≤ (12 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs R1]; exact pow_le_pow_left₀ (abs_nonneg _) hR1_abs 2
      have hR2le : R2 ≤ 1 := (abs_le.mp hR2_abs).2
      nlinarith [sq_nonneg R1]
    calc 12 * R2 * R1 ^ 2 / (1 + R) ^ 3
        ≤ (12 * 1 * (12 / 100 : ℝ) ^ 2) / (1 + R) ^ 3 := div_le_div_of_nonneg_right hnum (pow_nonneg h1R_pos.le 3)
      _ ≤ (12 * 1 * (12 / 100 : ℝ) ^ 2) / (9 / 10 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) h1R_ge 3)
  have ht4 : 0 ≤ 6 * R1 ^ 4 / (1 + R) ^ 4 := div_nonneg (by positivity) (pow_nonneg h1R_pos.le 4)
  have hsub_eq : R4 / (1 + R) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R) ^ 2 =
      R4 / (1 + R) + (-(4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R) ^ 2) := by ring
  linarith

-- ============================================================================
-- SECTION 4 (`GRH7b.2`): UNCONDITIONAL ALL-`n` DEGREE-2 TURÁN–JENSEN
--                        HYPERBOLICITY FOR DIRICHLET `L(s, χ_{-4})`!
-- ============================================================================

private theorem chi4Phi_radial_logSlope_monotone :
    MonotoneOn (fun u : ℝ => -chi4PhiDeriv u / (u * chi4Phi u)) (Set.Ioi 0) := by
  let L : ℝ → ℝ := fun u => Real.log (chi4Phi u)
  have hchain : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt chi4Phi (chi4PhiDeriv u) u ∧
      HasDerivAt (deriv L) (iteratedDeriv 2 L u) u ∧
      HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L u) u ∧
      HasDerivAt (iteratedDeriv 3 L) (-16 * chi4XVar u + chi4Log1RDeriv4 u) u := fun u hu => by
    have hc := hasDerivAt_log_chi4Phi_chain (u := u) (by linarith [Set.mem_Ici.mp hu])
    exact ⟨hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  have hL_d1 : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt L (chi4PhiDeriv u / chi4Phi u) u := fun u hu =>
    (hchain u hu).1.log (chi4_one_add_R_pos (by linarith [Set.mem_Ici.mp hu])).2.ne'
  have hL3_anti : AntitoneOn (iteratedDeriv 3 L) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hchain u hu).2.2.2.continuousAt)
      (fun u hu => (hchain u (Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hu))).2.2.2.differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hchain u hu0).2.2.2.deriv]; exact logChi4Phi_deriv4_nonpos hu0
  have hL2_anti : AntitoneOn (iteratedDeriv 2 L) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hchain u hu).2.2.1.continuousAt)
      (fun u hu => (hchain u (Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hu))).2.2.1.differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hchain u hu0).2.2.1.deriv]
        exact (hL3_anti (le_refl (0 : ℝ)) hu0 hu0).trans_eq log_chi4Phi_odd_derivs_zero.2
  have huL2_le_L1 : ∀ u ∈ Set.Ioi (0 : ℝ), u * iteratedDeriv 2 L u ≤ deriv L u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (deriv L) (iteratedDeriv 2 L) hu_pos
      (continuousOn_of_forall_continuousAt fun t ht => (hchain t ht.1).2.1.continuousAt)
      (fun t ht => (hchain t ht.1.le).2.1)
    rw [log_chi4Phi_odd_derivs_zero.1, sub_zero, sub_zero] at hξ_eq
    have hanti : iteratedDeriv 2 L u ≤ deriv L u / u := hξ_eq ▸ hL2_anti hξ_mem.1.le hu_pos.le hξ_mem.2.le
    have hmul := mul_le_mul_of_nonneg_left hanti hu_pos.le
    rwa [mul_div_cancel₀ _ hu_pos.ne'] at hmul
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -deriv L t / t) ((deriv L u - u * iteratedDeriv 2 L u) / u ^ 2) u := fun u hu => by
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    refine ((hchain u (Set.mem_Ioi.mp hu).le).2.1.neg.div (hasDerivAt_id u) hu_ne).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply]; field_simp [hu_ne]; ring
  have hmono_L : MonotoneOn (fun t : ℝ => -deriv L t / t) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hF_deriv u hu).continuousAt)
      (fun u hu => (hF_deriv u (by simpa [interior_Ioi] using hu)).differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu_mem : u ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hu
        rw [(hF_deriv u hu_mem).deriv]; exact div_nonneg (by linarith [huL2_le_L1 u hu_mem]) (sq_nonneg u)
  intro a ha b hb hab
  have hfa : -chi4PhiDeriv a / (a * chi4Phi a) = -deriv L a / a := by rw [(hL_d1 a (Set.mem_Ioi.mp ha).le).deriv]; ring
  have hfb : -chi4PhiDeriv b / (b * chi4Phi b) = -deriv L b / b := by rw [(hL_d1 b (Set.mem_Ioi.mp hb).le).deriv]; ring
  dsimp only; rw [hfa, hfb]; exact hmono_L ha hb hab

/-- **`GRH7b.2` (UNCONDITIONAL All-`n` Degree-2 Turán–Jensen Hyperbolicity for Dirichlet `L(s, χ_{-4})`):**
    First non-principal Dirichlet character all-`n` Turán–Jensen hyperbolicity theorem in the kernel!
    For EVERY `n : ℕ`, the exact Pólya–Jensen moments `γ_n(χ_{-4}) = charPolyaJensenGamma 4 chi4Z .odd1 n`
    of `L(s, χ_{-4})` satisfy:
    1. Strict positivity `0 < γ_n(χ_{-4})`;
    2. Turán's log-concavity inequality `γ_n(χ_{-4}) * γ_{n+2}(χ_{-4}) ≤ γ_{n+1}(χ_{-4})^2`;
    3. Full real-rootedness `IsHyperbolicRealPoly (jensenPoly γ_{χ_{-4}} 2 n)` for EVERY `n : ℕ`! -/
theorem dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic (n : ℕ) :
    let γ := charPolyaJensenGamma 4 chi4Z .odd1
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < chi4Phi u := fun u hu =>
    (chi4_one_add_R_pos (by linarith [Set.mem_Ioi.mp hu])).2
  have hcont0 : ContinuousWithinAt chi4Phi (Set.Ici 0) 0 :=
    (hasDerivAt_log_chi4Phi_chain (by norm_num : -(1 / 10 : ℝ) < 0)).1.continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt chi4Phi (chi4PhiDeriv u) u := fun u hu =>
    (hasDerivAt_log_chi4Phi_chain (by linarith [Set.mem_Ioi.mp hu])).1
  have hT0_dom : ∀ A : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      chi4T0 u * Real.exp (A * u) ≤ M * Real.exp (-u) := fun A => by
    obtain ⟨M, hM, hMbd⟩ := double_exp_dom_exp (by positivity : (0 : ℝ) < Real.pi / 4) (A + 3 / 2)
    refine ⟨4 * M, by positivity, fun u hu => ?_⟩
    unfold chi4T0 chi4XVar
    have harg : 4 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-(Real.pi / 4 * Real.exp (2 * u))) * Real.exp (A * u) =
        4 * Real.exp ((A + 3 / 2) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
      rw [mul_assoc 4, mul_assoc 4, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [harg, mul_assoc]; exact mul_le_mul_of_nonneg_left (hMbd u hu) (by norm_num)
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hpow_exp : ∀ (m : ℕ) {u : ℝ}, 0 ≤ u → u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u := fun m {u} hu =>
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
  have hphi_le_2T0 : ∀ u : ℝ, 0 ≤ u → chi4Phi u ≤ 2 * chi4T0 u := fun u hu => by
    rw [chi4Phi_eq_T0_mul_one_add_R]
    have hT0_nn : 0 ≤ chi4T0 u := by unfold chi4T0; positivity
    nlinarith [(abs_le.mp ((chi4_R_deriv_bounds hu).1.trans (by norm_num : (1 / 20 : ℝ) ≤ 1))).2]
  have hpow_phi_bd : ∀ (m : ℕ), ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → u ^ m * chi4Phi u ≤ C * Real.exp (-u) := fun m => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 1
    refine ⟨2 * (Nat.factorial m : ℝ) * M, fun u hu => ?_⟩
    calc u ^ m * chi4Phi u ≤ ((Nat.factorial m : ℝ) * Real.exp u) * (2 * chi4T0 u) :=
          mul_le_mul (hpow_exp m hu) (hphi_le_2T0 u hu) (chi4_one_add_R_pos (by linarith)).2.le (by positivity)
      _ = 2 * (Nat.factorial m : ℝ) * (chi4T0 u * Real.exp (1 * u)) := by rw [one_mul]; ring
      _ ≤ 2 * (Nat.factorial m : ℝ) * (M * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hMbd u hu) (by positivity)
      _ = 2 * (Nat.factorial m : ℝ) * M * Real.exp (-u) := by ring
  have hint_mom : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * chi4Phi u) (Set.Ioi 0) := fun k => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * k)
    refine (hint_e.const_mul C).mono'
      (((continuous_pow (2 * k)).continuousOn.mul
        (continuousOn_of_forall_continuousAt fun u hu => (hderiv u hu).continuousAt)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le)]
    exact hCbd u (Set.mem_Ioi.mp hu).le
  have hint_der : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * chi4PhiDeriv u) (Set.Ioi 0) := fun k => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 3
    have hcont_der : ContinuousOn chi4PhiDeriv (Set.Ioi 0) := by
      unfold chi4PhiDeriv
      refine ContinuousOn.mul (by unfold chi4T0 chi4XVar; fun_prop)
        (ContinuousOn.add (ContinuousOn.mul (by unfold chi4XVar; fun_prop)
          (continuousOn_const.add (continuousOn_of_forall_continuousAt fun u hu =>
            (chi4RSeries_hasDerivAt (by linarith [Set.mem_Ioi.mp hu])).1.continuousAt)))
          (continuousOn_of_forall_continuousAt fun u hu =>
            (chi4RSeries_hasDerivAt (by linarith [Set.mem_Ioi.mp hu])).2.1.continuousAt))
    refine (hint_e.const_mul (10 * (Nat.factorial (2 * k + 1) : ℝ) * M)).mono'
      (((continuous_pow (2 * k + 1)).continuousOn.mul hcont_der).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hder_le : |chi4PhiDeriv u| ≤ 10 * chi4T0 u * Real.exp (2 * u) := by
      unfold chi4PhiDeriv
      have hT0_nn : 0 ≤ chi4T0 u := by unfold chi4T0; positivity
      have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
      have hx_le : chi4XVar u ≤ Real.exp (2 * u) := by unfold chi4XVar; nlinarith [Real.pi_lt_four]
      have hR0 := abs_le.mp ((chi4_R_deriv_bounds hu0).1.trans (by norm_num : (1 / 20 : ℝ) ≤ 1))
      have hR1 : |chi4RSeries 1 u| ≤ 1 := (chi4_R_deriv_bounds hu0).2.1.trans (by norm_num)
      have hx_nn : 0 ≤ chi4XVar u := by unfold chi4XVar; positivity
      have h1 : |(3 / 2 : ℝ) - 2 * chi4XVar u| ≤ (3 / 2 : ℝ) + 2 * Real.exp (2 * u) := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |1 + chi4RSeries 0 u| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have hbr : |((3 / 2 : ℝ) - 2 * chi4XVar u) * (1 + chi4RSeries 0 u) + chi4RSeries 1 u| ≤ 10 * Real.exp (2 * u) :=
        (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg ((3 / 2 : ℝ) - 2 * chi4XVar u)])
      rw [abs_mul, abs_of_nonneg hT0_nn]; nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    calc u ^ (2 * k + 1) * |chi4PhiDeriv u|
        ≤ ((Nat.factorial (2 * k + 1) : ℝ) * Real.exp u) * (10 * chi4T0 u * Real.exp (2 * u)) :=
          mul_le_mul (hpow_exp (2 * k + 1) hu0) hder_le (abs_nonneg _) (by positivity)
      _ = 10 * (Nat.factorial (2 * k + 1) : ℝ) * (chi4T0 u * Real.exp (3 * u)) := by
          have he3 : Real.exp u * Real.exp (2 * u) = Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination 10 * (Nat.factorial (2 * k + 1) : ℝ) * chi4T0 u * he3
      _ ≤ 10 * (Nat.factorial (2 * k + 1) : ℝ) * (M * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hMbd u hu0) (by positivity)
      _ = 10 * (Nat.factorial (2 * k + 1) : ℝ) * M * Real.exp (-u) := by ring
  have htend : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * chi4Phi u) atTop (𝓝 0) := fun k => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * k + 1)
    exact squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (chi4_one_add_R_pos (by linarith)).2.le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hCbd u hu)
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
  exact turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone hpos hcont0 hderiv hint_mom hint_der htend
    chi4Phi_radial_logSlope_monotone n

end

#print axioms logChi4Phi_deriv4_nonpos
#print axioms dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
