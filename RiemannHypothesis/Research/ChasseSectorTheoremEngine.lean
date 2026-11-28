module

public import RiemannHypothesis.Research.WalshAdditiveConvolutionAndLanglandsRow0LiftEngine
public import RiemannHypothesis.Research.RealZeroJensenTransferEngine
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ChasseSectorTheoremEngine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge HigherDegJensenHyperbolicityBridge
open PolarDerivAndSzegoEngine AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open LanglandsSelbergProductAndAdditivityBridge MaloSchurInterlacingAndHigherTuranRow0Engine
open WalshAdditiveConvolutionAndLanglandsRow0LiftEngine

@[expose] public section

/-!
# `GRH59b` (Part 1) — Chasse's Sector Theorem (`2011`/`2013`, All Shifts `n ≥ 0`)

- Closed/strict left sector `|arg(-z)| ≤ δ` (`τ = tan δ`), Gauss–Lucas derivative invariance
  (`rootSet_derivative_subset_convexHull_rootSet`), and exact quadratic sector discriminant
  `d * b^2 ≤ r^2 + b^2` (`d * sin^2 δ ≤ 1`), sharp at `d > ⌊1 / sin^2 δ⌋`.
- Inductive `walshAddConv` lift to arbitrary real polynomials and genus-0 entire limits via
  Borel–Carathéodory sector zero-peeling on `ball 0 1`, for ALL `1 ≤ d ≤ ⌊1 / sin^2 δ⌋` and ALL `n ≥ 0`.
-/

/-- Closed left sector `{z : ℂ | z.re ≤ 0 ∧ |z.im| ≤ τ * (-z.re)}` (`τ = tan δ ≥ 0`). -/
def closedLeftSector (τ : ℝ) : Set ℂ := {z : ℂ | z.re ≤ 0 ∧ |z.im| ≤ τ * (-z.re)}

/-- Strict left sector `{z : ℂ | z.re < 0 ∧ |z.im| ≤ τ * (-z.re)}` (`0 ∉ strictLeftSector τ`). -/
def strictLeftSector (τ : ℝ) : Set ℂ := {z : ℂ | z.re < 0 ∧ |z.im| ≤ τ * (-z.re)}

/-- Taylor-scaled coefficient sequence `polyGamma P k = k! * P.coeff k`. -/
noncomputable def polyGamma (P : ℝ[X]) (k : ℕ) : ℝ := (Nat.factorial k : ℝ) * P.coeff k

private lemma mem_strictLeftSector_of_closed_ne_zero {τ : ℝ} {z : ℂ}
    (hz : z ∈ closedLeftSector τ) (hz0 : z ≠ 0) : z ∈ strictLeftSector τ := by
  refine ⟨lt_of_le_of_ne hz.1 fun hre => hz0 ?_, hz.2⟩
  exact Complex.ext hre (abs_nonpos_iff.mp (by simpa [hre] using hz.2))

private lemma convex_closedLeftSector {τ : ℝ} (_hτ : 0 ≤ τ) : Convex ℝ (closedLeftSector τ) :=
  convex_iff_add_mem.mpr fun x hx y hy a b ha hb _ => by
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
    have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
    refine ⟨by rw [hre]; nlinarith [hx.1, hy.1], ?_⟩; rw [him, hre]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (τ * (-x.re)) + b * (τ * (-y.re)) := by gcongr; exact hx.2; exact hy.2
      _ = τ * (-(a * x.re + b * y.re)) := by ring

private lemma convex_strictLeftSector {τ : ℝ} (hτ : 0 ≤ τ) : Convex ℝ (strictLeftSector τ) :=
  convex_iff_add_mem.mpr fun x hx y hy a b ha hb hab => by
    have hmem := convex_iff_add_mem.mp (convex_closedLeftSector hτ) ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ ha hb hab
    refine ⟨?_, hmem.2⟩; rw [show (a • x + b • y).re = a * x.re + b * y.re by simp [Complex.real_smul]]
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]; exact hy.1
    · nlinarith [hx.1, hy.1]

lemma sin_sq_le_inv_iff_tan_sq {δ : ℝ} (hδ1 : δ < Real.pi / 2) {d : ℕ} (hδ0' : -(Real.pi / 2) < δ) :
    (d : ℝ) * Real.sin δ ^ 2 ≤ 1 ↔ ((d : ℝ) - 1) * Real.tan δ ^ 2 ≤ 1 := by
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨hδ0', hδ1⟩
  have hid := Real.sin_sq_add_cos_sq δ; have htan := Real.tan_eq_sin_div_cos δ
  have h1t : 1 + Real.tan δ ^ 2 = 1 / Real.cos δ ^ 2 := by rw [htan]; field_simp [hcos.ne']; linarith
  have hs2 : Real.sin δ ^ 2 * (1 + Real.tan δ ^ 2) = Real.tan δ ^ 2 := by rw [h1t, htan]; field_simp [hcos.ne']
  have hpos : 0 < 1 + Real.tan δ ^ 2 := by positivity
  constructor <;> intro h
  · have hm := mul_le_mul_of_nonneg_right h hpos.le; rw [mul_assoc, hs2, one_mul] at hm; linarith
  · have hm : (d : ℝ) * Real.sin δ ^ 2 * (1 + Real.tan δ ^ 2) ≤ 1 * (1 + Real.tan δ ^ 2) := by rw [mul_assoc, hs2]; linarith
    exact le_of_mul_le_mul_right hm hpos

/-- **`GRH59b.1a` (Convex Left Sector & Gauss–Lucas Derivative Invariance):** -/
theorem convex_closedLeftSector_and_gaussLucas_invariant :
    (∀ {τ : ℝ}, 0 ≤ τ → Convex ℝ (closedLeftSector τ) ∧ Convex ℝ (strictLeftSector τ)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ < Real.pi / 2 → ∀ {d : ℕ},
      (d : ℝ) * Real.sin δ ^ 2 ≤ 1 ↔ ((d : ℝ) - 1) * Real.tan δ ^ 2 ≤ 1) ∧
    (∀ {τ : ℝ}, 0 ≤ τ → ∀ (P : ℝ[X]) (n : ℕ),
      (∀ z : ℂ, Polynomial.aeval z P = 0 → z ∈ strictLeftSector τ) →
      (n ≤ P.natDegree → (Polynomial.derivative^[n] P).coeff 0 ≠ 0 ∧
        ∀ z : ℂ, Polynomial.aeval z (Polynomial.derivative^[n] P) = 0 → z ∈ strictLeftSector τ) ∧
      ((Polynomial.derivative^[n] P).rootSet ℂ ⊆ strictLeftSector τ)) := by
  have hstep : ∀ {τ : ℝ}, 0 ≤ τ → ∀ {P : ℝ[X]}, 0 < P.natDegree →
      (∀ z : ℂ, Polynomial.aeval z P = 0 → z ∈ strictLeftSector τ) →
      ∀ z : ℂ, Polynomial.aeval z P.derivative = 0 → z ∈ strictLeftSector τ := by
    intro τ hτ P hdeg hP z hz
    have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; exact Nat.not_lt_zero 0 hdeg
    let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
    have hPC_deg : 0 < PC.degree := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hP0),
        Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]; exact_mod_cast hdeg
    have hhull : convexHull ℝ (PC.rootSet ℂ) ⊆ strictLeftSector τ :=
      (convex_strictLeftSector hτ).convexHull_subset_iff.mpr fun w hw => by
        rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval] at hw
        exact hP w (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hw.2)
    have hder_ne : P.derivative ≠ 0 := fun hd0 => by
      have h0 : P.natDegree = 0 := by rw [Polynomial.eq_C_of_derivative_eq_zero hd0, Polynomial.natDegree_C]
      lia
    have hPCd_ne : PC.derivative ≠ 0 := by
      dsimp only [PC]; rw [Polynomial.derivative_map]; exact Polynomial.map_ne_zero hder_ne
    have hz_mem : z ∈ PC.derivative.rootSet ℂ := by
      rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval]; refine ⟨hPCd_ne, ?_⟩
      dsimp only [PC]; rw [Polynomial.derivative_map]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hz; exact hz
    exact hhull (Polynomial.rootSet_derivative_subset_convexHull_rootSet hPC_deg hz_mem)
  refine ⟨fun hτ => ⟨convex_closedLeftSector hτ, convex_strictLeftSector hτ⟩,
    fun h0 h1 => sin_sq_le_inv_iff_tan_sq h1 (by linarith [Real.pi_pos]), fun {τ} hτ P n hP => ?_⟩
  have hnd : ∀ k, (Polynomial.derivative^[k] P).natDegree = P.natDegree - k := fun k => by
    induction k with | zero => simp | succ j ihj => rw [Function.iterate_succ_apply', Polynomial.natDegree_derivative, ihj]; lia
  have hle : ∀ m : ℕ, m ≤ P.natDegree → (Polynomial.derivative^[m] P).coeff 0 ≠ 0 ∧
      ∀ z : ℂ, Polynomial.aeval z (Polynomial.derivative^[m] P) = 0 → z ∈ strictLeftSector τ := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨fun h0 => ?_, hP⟩
      simp only [Function.iterate_zero, id_eq] at h0
      exact lt_irrefl 0 (by simpa using (hP 0 (by rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, h0, map_zero])).1)
    | succ m ih =>
      intro hm; have hstep_z : ∀ z : ℂ, Polynomial.aeval z (Polynomial.derivative^[m + 1] P) = 0 → z ∈ strictLeftSector τ := by
        rw [Function.iterate_succ_apply']; exact hstep hτ (by rw [hnd]; lia) (ih (Nat.le_of_succ_le hm)).2
      exact ⟨fun h0 => lt_irrefl 0 (by simpa using (hstep_z 0 (by rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, h0, map_zero])).1), hstep_z⟩
  refine ⟨hle n, fun z hz => ?_⟩; rw [Polynomial.mem_rootSet'] at hz
  by_cases hn : n ≤ P.natDegree
  · exact (hle n hn).2 z hz.2
  · have htop : Polynomial.derivative^[P.natDegree + 1] P = 0 := by
      rw [Function.iterate_succ_apply', Polynomial.eq_C_of_natDegree_eq_zero (p := Polynomial.derivative^[P.natDegree] P) (by rw [hnd, Nat.sub_self]), Polynomial.derivative_C]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.mp hn : P.natDegree + 1 ≤ n)
    have hzero : Polynomial.derivative^[m + (P.natDegree + 1)] P = 0 := by
      clear hz hn; induction m with
      | zero => simpa using htop
      | succ m ihm => rw [show m + 1 + (P.natDegree + 1) = (m + (P.natDegree + 1)) + 1 by lia, Function.iterate_succ_apply', ihm, Polynomial.derivative_zero]
    rw [hzero, Polynomial.map_zero] at hz; exact absurd rfl hz.1

private lemma coeff_X_pow_mul (m : ℕ) (f : ℝ[X]) (k : ℕ) :
    (Polynomial.X ^ m * f).coeff k = if m ≤ k then f.coeff (k - m) else 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => cases k with
    | zero => rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]; simp
    | succ k => rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul, ih k]; simp

private lemma polyGamma_mul (P Q : ℝ[X]) :
    polyGamma (P * Q) = jensenBinomConv (polyGamma P) (polyGamma Q) := by
  ext n; unfold polyGamma jensenBinomConv
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => P.coeff x * Q.coeff y) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfac : (Nat.factorial n : ℝ) = (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
  rw [hfac]; ring

private lemma aeval_recip_jensen_rel (γ : ℕ → ℝ) (d : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Polynomial.aeval z (recipJensenPoly γ d 0) = z ^ d * Polynomial.aeval z⁻¹ (jensenPoly γ d 0) := by
  unfold recipJensenPoly jensenPoly; rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => d - k)
    (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; lia))
    (fun k₁ hk₁ k₂ hk₂ h12 => by have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; lia)
    (fun k hk => ⟨d - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; lia), by have := Finset.mem_range.mp hk; lia⟩)
    (fun k hk => ?_)
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, zero_add]
  have hpow : z ^ k = z ^ d * (z⁻¹) ^ (d - k) := by
    calc z ^ k = z ^ k * (z ^ (d - k) * (z⁻¹) ^ (d - k)) := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
      _ = (z ^ k * z ^ (d - k)) * (z⁻¹) ^ (d - k) := by ring
      _ = z ^ d * (z⁻¹) ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hkd]
  rw [Nat.choose_symm hkd, hpow]; ring

private lemma recipJensenPoly_to_jensenPoly {γ : ℕ → ℝ} {d : ℕ}
    (hR : IsHyperbolicRealPoly (recipJensenPoly γ d 0)) : IsHyperbolicRealPoly (jensenPoly γ d 0) := by
  intro z hz; rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hrel := aeval_recip_jensen_rel γ d (one_div_ne_zero hz0); rw [one_div, inv_inv, hz, mul_zero] at hrel
    have him := hR (1 / z) (by simpa [one_div] using hrel); rw [one_div, Complex.inv_im] at him
    linarith [(div_eq_zero_iff.mp him).resolve_right (Complex.normSq_pos.mpr hz0).ne']

private lemma chasse_quad_factor_eq {r b : ℝ} (d : ℕ) (hd : 2 ≤ d) :
    let Q := (Polynomial.X + Polynomial.C r) ^ 2 + Polynomial.C (b ^ 2)
    recipJensenPoly (polyGamma Q) d 0 = Polynomial.X ^ (d - 2) *
      (Polynomial.C (r ^ 2 + b ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * (d : ℝ) * r) * Polynomial.X + Polynomial.C ((d : ℝ) * ((d : ℝ) - 1))) := by
  intro Q
  have hQexp : Q = Polynomial.X ^ 2 + Polynomial.C (2 * r) * Polynomial.X + Polynomial.C (r ^ 2 + b ^ 2) := Polynomial.funext fun y => by
    dsimp only [Q]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
  have hQc : ∀ m : ℕ, polyGamma Q m = if m = 0 then r ^ 2 + b ^ 2 else if m = 1 then 2 * r else if m = 2 then 2 else 0 := fun m => by
    unfold polyGamma; rw [hQexp]
    rcases m with _ | _ | _ | m <;> simp only [Nat.factorial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] <;> norm_num
  ext k; rw [recipJensenPoly_coeff, coeff_X_pow_mul]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte, zero_add]; by_cases hk2 : d - 2 ≤ k
    · simp only [hk2, ↓reduceIte]; rcases (by lia : k = d ∨ k = d - 1 ∨ k = d - 2) with hk | hk | hk
      · rw [hk, Nat.sub_self, hQc, show d - (d - 2) = 2 by lia]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; simp
      · rw [hk, show d - (d - 1) = 1 by lia, show d - 1 - (d - 2) = 1 by lia, hQc, ← Nat.choose_symm (by lia : d - 1 ≤ d),
          show d - (d - 1) = 1 by lia, Nat.choose_one_right]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; simp; ring
      · rw [hk, show d - (d - 2) = 2 by lia, hQc, ← Nat.choose_symm (by lia : d - 2 ≤ d), show d - (d - 2) = 2 by lia]
        have hdesc : (2 : ℝ) * (Nat.choose d 2 : ℝ) = (Nat.descFactorial d 2 : ℝ) := by exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose d 2).symm
        have hd_desc : (Nat.descFactorial d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by lia : 1 ≤ d)]; simp; ring
        simp only [Nat.sub_self, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        simp; linarith
    · simp only [hk2, ↓reduceIte]; have : 3 ≤ d - k := by lia
      rw [hQc]; split_ifs <;> lia
  · simp only [hkd, ↓reduceIte]; split_ifs with hk2
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show k - (d - 2) ≠ 2 by lia, show (1 : ℕ) ≠ k - (d - 2) by lia, show k - (d - 2) ≠ 0 by lia, ↓reduceIte, mul_zero, add_zero]
    · rfl

/-- **`GRH59b.1b` (Exact Chasse Quadratic Discriminant Equivalence & Sharpness):** -/
theorem chasse_quadratic_discriminant_iff {r b : ℝ} (_hr : 0 < r) {d : ℕ} (hd : 1 ≤ d) :
    let Q := (Polynomial.X + Polynomial.C r) ^ 2 + Polynomial.C (b ^ 2)
    (IsHyperbolicRealPoly (recipJensenPoly (polyGamma Q) d 0) ↔ (d = 1 ∨ (d : ℝ) * b ^ 2 ≤ r ^ 2 + b ^ 2)) ∧
    (IsHyperbolicRealPoly (jensenPoly (polyGamma Q) d 0) ↔ (d = 1 ∨ (d : ℝ) * b ^ 2 ≤ r ^ 2 + b ^ 2)) := by
  intro Q; have hrb_pos : 0 < r ^ 2 + b ^ 2 := by positivity
  have hQexp : Q = Polynomial.X ^ 2 + Polynomial.C (2 * r) * Polynomial.X + Polynomial.C (r ^ 2 + b ^ 2) := Polynomial.funext fun y => by
    dsimp only [Q]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hhyp1 : IsHyperbolicRealPoly (recipJensenPoly (polyGamma Q) 1 0) := by
      have hR1 : recipJensenPoly (polyGamma Q) 1 0 = Polynomial.C (r ^ 2 + b ^ 2) * Polynomial.X + Polynomial.C (2 * r) := by
        ext k; rw [recipJensenPoly_coeff, hQexp]
        rcases k with _ | _ | k <;> simp only [polyGamma, Nat.factorial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] <;> norm_num
      rw [hR1]; intro z hz
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
      have him := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im, mul_zero] at him
      exact (mul_eq_zero.mp him).resolve_left hrb_pos.ne'
    exact ⟨⟨fun _ => Or.inl rfl, fun _ => hhyp1⟩, ⟨fun _ => Or.inl rfl, fun _ => recipJensenPoly_to_jensenPoly hhyp1⟩⟩
  · have hfac := chasse_quad_factor_eq (r := r) (b := b) d hd2
    set quad : ℝ[X] := Polynomial.C (r ^ 2 + b ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * (d : ℝ) * r) * Polynomial.X + Polynomial.C ((d : ℝ) * ((d : ℝ) - 1))
    have hex_nr : r ^ 2 + b ^ 2 < (d : ℝ) * b ^ 2 → ∃ z₀ : ℂ, z₀ ≠ 0 ∧ z₀.im ≠ 0 ∧ Polynomial.aeval z₀ (recipJensenPoly (polyGamma Q) d 0) = 0 := fun hgt => by
      let Δ : ℝ := (d : ℝ) * ((d : ℝ) * b ^ 2 - (r ^ 2 + b ^ 2)); have hΔ : 0 < Δ := mul_pos (Nat.cast_pos.mpr hd) (sub_pos.mpr hgt)
      let z₀ : ℂ := ((-(d : ℝ) * r : ℝ) + Complex.I * (Real.sqrt Δ : ℂ)) / ((r ^ 2 + b ^ 2 : ℝ) : ℂ)
      have hzim : z₀.im = Real.sqrt Δ / (r ^ 2 + b ^ 2) := by dsimp only [z₀]; rw [Complex.div_ofReal_im]; simp
      have him_ne : z₀.im ≠ 0 := hzim ▸ (div_pos (Real.sqrt_pos.mpr hΔ) hrb_pos).ne'
      have hq0 : Polynomial.aeval z₀ quad = 0 := by
        have hrbC : (r : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hrb_pos.ne'
        have hq_val : Polynomial.aeval z₀ quad = ((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * z₀ ^ 2 + 2 * (d : ℂ) * (r : ℂ) * z₀ + (d : ℂ) * ((d : ℂ) - 1) := by
          dsimp only [quad]; simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]; push_cast; ring
        have hsq : (Real.sqrt Δ : ℂ) ^ 2 = (d : ℂ) * ((d : ℂ) * (b : ℂ) ^ 2 - ((r : ℂ) ^ 2 + (b : ℂ) ^ 2)) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ.le]; dsimp only [Δ]; push_cast; ring
        have hz₀_val : ((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * z₀ = -(d : ℂ) * (r : ℂ) + Complex.I * (Real.sqrt Δ : ℂ) := by
          dsimp only [z₀]; push_cast; field_simp [hrbC]
        have hmult : ((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * (((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * z₀ ^ 2 + 2 * (d : ℂ) * (r : ℂ) * z₀ + (d : ℂ) * ((d : ℂ) - 1)) = 0 := by
          have h1 : ((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * (((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * z₀ ^ 2 + 2 * (d : ℂ) * (r : ℂ) * z₀ + (d : ℂ) * ((d : ℂ) - 1)) =
              (((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * z₀) ^ 2 + 2 * (d : ℂ) * (r : ℂ) * (((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * z₀) +
                ((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * ((d : ℂ) * ((d : ℂ) - 1)) := by ring
          rw [h1, hz₀_val]
          have h2 : (-(d : ℂ) * (r : ℂ) + Complex.I * (Real.sqrt Δ : ℂ)) ^ 2 +
              2 * (d : ℂ) * (r : ℂ) * (-(d : ℂ) * (r : ℂ) + Complex.I * (Real.sqrt Δ : ℂ)) +
              ((r : ℂ) ^ 2 + (b : ℂ) ^ 2) * ((d : ℂ) * ((d : ℂ) - 1)) =
              ((d : ℂ) * ((d : ℂ) * (b : ℂ) ^ 2 - ((r : ℂ) ^ 2 + (b : ℂ) ^ 2)) - (Real.sqrt Δ : ℂ) ^ 2) +
              (Real.sqrt Δ : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by ring
          rw [h2, hsq, Complex.I_sq]; ring
        rw [hq_val]; exact (mul_eq_zero.mp hmult).resolve_left hrbC
      exact ⟨z₀, fun h0 => him_ne (by simp [h0]), him_ne, by rw [hfac, map_mul, hq0, mul_zero]⟩
    have hR_hyp_iff : IsHyperbolicRealPoly (recipJensenPoly (polyGamma Q) d 0) ↔ (d : ℝ) * b ^ 2 ≤ r ^ 2 + b ^ 2 := by
      constructor
      · intro hhyp; by_contra! hgt; obtain ⟨z₀, _, him_ne, hR0⟩ := hex_nr hgt; exact him_ne (hhyp z₀ hR0)
      · intro hle
        let Δ : ℝ := (d : ℝ) * (r ^ 2 + b ^ 2 - (d : ℝ) * b ^ 2); have hs2 : Real.sqrt Δ ^ 2 = (d : ℝ) * (r ^ 2 + b ^ 2 - (d : ℝ) * b ^ 2) := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hle))
        let r₁ : ℝ := (-(d : ℝ) * r - Real.sqrt Δ) / (r ^ 2 + b ^ 2); let r₂ : ℝ := (-(d : ℝ) * r + Real.sqrt Δ) / (r ^ 2 + b ^ 2)
        have hr1 : (r ^ 2 + b ^ 2) * r₁ = -(d : ℝ) * r - Real.sqrt Δ := by dsimp only [r₁]; field_simp [hrb_pos.ne']
        have hr2 : (r ^ 2 + b ^ 2) * r₂ = -(d : ℝ) * r + Real.sqrt Δ := by dsimp only [r₂]; field_simp [hrb_pos.ne']
        have hquad_eq : quad = Polynomial.C (r ^ 2 + b ^ 2) * (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := Polynomial.funext fun y => by
          dsimp only [quad, r₁, r₂]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          have hmul : (r ^ 2 + b ^ 2) * (((r ^ 2 + b ^ 2) * y ^ 2 + 2 * (d : ℝ) * r * y + (d : ℝ) * ((d : ℝ) - 1)) -
              (r ^ 2 + b ^ 2) * (y - r₁) * (y - r₂)) = 0 := by
            have h1 : (r ^ 2 + b ^ 2) * (((r ^ 2 + b ^ 2) * y ^ 2 + 2 * (d : ℝ) * r * y + (d : ℝ) * ((d : ℝ) - 1)) -
                (r ^ 2 + b ^ 2) * (y - r₁) * (y - r₂)) =
                (r ^ 2 + b ^ 2) * ((r ^ 2 + b ^ 2) * y ^ 2 + 2 * (d : ℝ) * r * y + (d : ℝ) * ((d : ℝ) - 1)) -
                ((r ^ 2 + b ^ 2) * y - (r ^ 2 + b ^ 2) * r₁) * ((r ^ 2 + b ^ 2) * y - (r ^ 2 + b ^ 2) * r₂) := by ring
            rw [h1, hr1, hr2]
            have h2 : (r ^ 2 + b ^ 2) * ((r ^ 2 + b ^ 2) * y ^ 2 + 2 * (d : ℝ) * r * y + (d : ℝ) * ((d : ℝ) - 1)) -
                ((r ^ 2 + b ^ 2) * y - (-(d : ℝ) * r - Real.sqrt Δ)) * ((r ^ 2 + b ^ 2) * y - (-(d : ℝ) * r + Real.sqrt Δ)) =
                Real.sqrt Δ ^ 2 - (d : ℝ) * (r ^ 2 + b ^ 2 - (d : ℝ) * b ^ 2) := by ring
            rw [h2, hs2, sub_self]
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hrb_pos.ne')
        rw [hfac, hquad_eq]; intro z hz
        simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, mul_eq_zero, sub_eq_zero] at hz
        rcases hz with hx | ((hc | h1) | h2)
        · rw [eq_zero_of_pow_eq_zero hx, Complex.zero_im]
        · exact absurd (Complex.ofReal_eq_zero.mp hc) hrb_pos.ne'
        · rw [h1, Complex.ofReal_im]
        · rw [h2, Complex.ofReal_im]
    refine ⟨by rw [hR_hyp_iff]; exact ⟨Or.inr, fun h => h.resolve_left (by lia)⟩, ⟨fun hJ => ?_, fun h => recipJensenPoly_to_jensenPoly (hR_hyp_iff.mpr (h.resolve_left (by lia)))⟩⟩
    by_contra! hnot; obtain ⟨z₀, hz₀_ne, him_ne, hR0⟩ := hex_nr hnot.2
    have hrel := aeval_recip_jensen_rel (polyGamma Q) d hz₀_ne; rw [hR0] at hrel
    have him := hJ z₀⁻¹ ((mul_eq_zero.mp hrel.symm).resolve_left (pow_ne_zero d hz₀_ne)); rw [Complex.inv_im] at him
    exact him_ne (by linarith [(div_eq_zero_iff.mp him).resolve_right (Complex.normSq_pos.mpr hz₀_ne).ne'])

private lemma recipJensenPoly_polyGamma_const {c : ℝ} (hc : c ≠ 0) (d : ℕ) :
    IsHyperbolicRealPoly (recipJensenPoly (polyGamma (Polynomial.C c)) d 0) ∧ (recipJensenPoly (polyGamma (Polynomial.C c)) d 0).natDegree = d := by
  have heq : recipJensenPoly (polyGamma (Polynomial.C c)) d 0 = Polynomial.C c * Polynomial.X ^ d := by
    ext k; rw [recipJensenPoly_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; unfold polyGamma
    by_cases hkd : k ≤ d
    · simp only [hkd, ↓reduceIte, zero_add]
      by_cases hk : k = d; · subst hk; simp
      · simp [Polynomial.coeff_C, show d - k ≠ 0 by lia, hk]
    · simp [hkd, show k ≠ d by lia]
  rw [heq]; refine ⟨fun z hz => ?_, by rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]⟩
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hc)
  cases d with | zero => simp at hz' | succ d => rw [eq_zero_of_pow_eq_zero hz', Complex.zero_im]

private lemma recipJensenPoly_polyGamma_linear {r : ℝ} (hr : r ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    IsHyperbolicRealPoly (recipJensenPoly (polyGamma (Polynomial.X + Polynomial.C r)) d 0) ∧
    (recipJensenPoly (polyGamma (Polynomial.X + Polynomial.C r)) d 0).natDegree = d := by
  have heq : recipJensenPoly (polyGamma (Polynomial.X + Polynomial.C r)) d 0 =
      Polynomial.X ^ (d - 1) * (Polynomial.C r * Polynomial.X + Polynomial.C (d : ℝ)) := by
    ext k; rw [recipJensenPoly_coeff, coeff_X_pow_mul]; unfold polyGamma
    by_cases hkd : k ≤ d
    · simp only [hkd, ↓reduceIte, zero_add]; by_cases hk1 : d - 1 ≤ k
      · simp only [hk1, ↓reduceIte]; rcases eq_or_lt_of_le hkd with hkeq | _
        · rw [hkeq, Nat.sub_self, show d - (d - 1) = 1 by lia]; simp [Polynomial.coeff_X, Polynomial.coeff_C]
        · have hk_eq : k = d - 1 := by lia
          rw [hk_eq, Nat.sub_self, show d - (d - 1) = 1 by lia, ← Nat.choose_symm (by lia : d - 1 ≤ d), show d - (d - 1) = 1 by lia, Nat.choose_one_right]
          simp [Polynomial.coeff_X, Polynomial.coeff_C]
      · simp only [hk1, ↓reduceIte]; rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
        simp [show (1 : ℕ) ≠ d - k by lia, show d - k ≠ 0 by lia]
    · simp only [hkd, ↓reduceIte]; split_ifs with hk1
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
          show (1 : ℕ) ≠ k - (d - 1) by lia, show k - (d - 1) ≠ 0 by lia, ↓reduceIte, mul_zero, add_zero]
      · rfl
  rw [heq]; refine ⟨fun z hz => ?_, ?_⟩
  · simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
    rcases mul_eq_zero.mp hz with hx | hl
    · rcases Nat.eq_zero_or_pos (d - 1) with h0 | _
      · rw [h0, pow_zero] at hx; exact absurd hx one_ne_zero
      · rw [eq_zero_of_pow_eq_zero hx, Complex.zero_im]
    · have him : r * z.im = 0 := by simpa using congrArg Complex.im hl
      exact (mul_eq_zero.mp him).resolve_left hr
  · have hlin_ne : Polynomial.C r * Polynomial.X + Polynomial.C (d : ℝ) ≠ 0 := fun h0 => by
      have := congrArg (fun p : ℝ[X] => p.coeff 1) h0; simp [hr] at this
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hlin_ne, Polynomial.natDegree_X_pow]
    have hdeg1 : (Polynomial.C r * Polynomial.X + Polynomial.C (d : ℝ)).natDegree = 1 :=
      le_antisymm ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))) (Polynomial.le_natDegree_of_ne_zero (by simp [hr]))
    rw [hdeg1]; lia

private lemma walshAddConv_coeff_top {d : ℕ} {R₁ R₂ : ℝ[X]} (hR₁ : R₁.natDegree ≤ d) :
    (walshAddConv d R₁ R₂).coeff d = R₁.coeff d * R₂.coeff d := by
  rw [walshAddConv_coeff, Finset.sum_eq_single d (fun j hj hne => by
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR₁ (by lia)), mul_zero])
    (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h)]
  rw [Nat.sub_self, zero_add]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]

private lemma recipJensenPoly_mul_hyperbolic {d : ℕ} (hd : 1 ≤ d) {A Q : ℝ[X]} (hAc0 : A.coeff 0 ≠ 0) (hQc0 : Q.coeff 0 ≠ 0)
    (hA : IsHyperbolicRealPoly (recipJensenPoly (polyGamma A) d 0)) (hQ : IsHyperbolicRealPoly (recipJensenPoly (polyGamma Q) d 0))
    (hQ_deg : (recipJensenPoly (polyGamma Q) d 0).natDegree = d) :
    IsHyperbolicRealPoly (recipJensenPoly (polyGamma (A * Q)) d 0) ∧ (recipJensenPoly (polyGamma (A * Q)) d 0).natDegree = d := by
  have hA_deg : (recipJensenPoly (polyGamma A) d 0).natDegree = d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [recipJensenPoly_coeff]; simp [not_le.mpr hk])
      (Polynomial.le_natDegree_of_ne_zero (by rw [recipJensenPoly_coeff]; simp [polyGamma, hAc0]))
  have heq_w : recipJensenPoly (polyGamma (A * Q)) d 0 = walshAddConv d (recipJensenPoly (polyGamma A) d 0) (recipJensenPoly (polyGamma Q) d 0) := by
    rw [polyGamma_mul, jensenPoly_binomConv_hyperbolic_lift_allDeg.1]
  have htop := walshAddConv_coeff_top (R₂ := recipJensenPoly (polyGamma Q) d 0) hA_deg.le
  have hc_mul : (recipJensenPoly (polyGamma A) d 0).coeff d * (recipJensenPoly (polyGamma Q) d 0).coeff d ≠ 0 := by
    rw [recipJensenPoly_coeff, recipJensenPoly_coeff]; simp [polyGamma, hAc0, hQc0]
  have hne_w : walshAddConv d (recipJensenPoly (polyGamma A) d 0) (recipJensenPoly (polyGamma Q) d 0) ≠ 0 := fun h0 => hc_mul (by rw [← htop, h0, Polynomial.coeff_zero])
  rw [heq_w]; exact ⟨walshAddConv_hyperbolic_of_hyperbolic hd hA hQ hA_deg hQ_deg.le hne_w,
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [← heq_w, recipJensenPoly_coeff]; simp [not_le.mpr hk]) (Polynomial.le_natDegree_of_ne_zero (htop ▸ hc_mul))⟩

private lemma recipJensenPoly_polyGamma_strictSector {τ : ℝ} (_hτ : 0 ≤ τ) {d : ℕ} (hd : 1 ≤ d) (hτd : ((d : ℝ) - 1) * τ ^ 2 ≤ 1) :
    ∀ (m : ℕ) (P : ℝ[X]), P.natDegree ≤ m → P.coeff 0 ≠ 0 → (∀ z : ℂ, Polynomial.aeval z P = 0 → z ∈ strictLeftSector τ) →
      IsHyperbolicRealPoly (recipJensenPoly (polyGamma P) d 0) ∧ (recipJensenPoly (polyGamma P) d 0).natDegree = d := by
  intro m; induction m with
  | zero => intro P hdeg hc0 _; rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)] at hc0 ⊢; exact recipJensenPoly_polyGamma_const (by simpa using hc0) d
  | succ m ih =>
    intro P hdeg hc0 hP; rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hc0 ⊢; exact recipJensenPoly_polyGamma_const (by simpa using hc0) d
    · have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd_pos; exact Nat.not_lt_zero 0 hd_pos
      let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
      have hPC_deg : PC.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hP0), Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]; exact_mod_cast hd_pos.ne'
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PC hPC_deg
      have hz_ae : Polynomial.aeval z P = 0 := by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hz
      have hz_sec := hP z hz_ae
      by_cases hzim : z.im = 0
      · let r : ℝ := -z.re; have hr_pos : 0 < r := neg_pos.mpr hz_sec.1
        have hPr : P.eval (-r) = 0 := by
          have hz_r : z = algebraMap ℝ ℂ (-r) := Complex.ext (by simp [r]) hzim
          rw [hz_r, Polynomial.aeval_def, Polynomial.eval₂_hom] at hz_ae; exact Complex.ofReal_eq_zero.mp hz_ae
        obtain ⟨Q, hPQ⟩ := show Polynomial.X + Polynomial.C r ∣ P by simpa [sub_neg_eq_add] using Polynomial.dvd_iff_isRoot.mpr hPr
        have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hPQ; exact hP0 hPQ
        have hQ_deg : Q.natDegree ≤ m := by have := congrArg Polynomial.natDegree hPQ; rw [Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero r) hQ0, Polynomial.natDegree_X_add_C] at this; lia
        have hQc0 : Q.coeff 0 ≠ 0 := fun h0 => hc0 (by rw [hPQ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero Q, h0, mul_zero])
        have ihQ := ih Q hQ_deg hQc0 (fun w hw => hP w (by rw [hPQ, map_mul, hw, mul_zero]))
        rw [hPQ]; exact recipJensenPoly_mul_hyperbolic hd (by simp [hr_pos.ne']) hQc0 (recipJensenPoly_polyGamma_linear hr_pos.ne' hd).1 ihQ.1 ihQ.2
      · let r : ℝ := -z.re; let b : ℝ := z.im; have hr_pos : 0 < r := neg_pos.mpr hz_sec.1
        let Fq : ℝ[X] := (Polynomial.X + Polynomial.C r) ^ 2 + Polynomial.C (b ^ 2)
        have hFq_monic : Fq.Monic := (Polynomial.monic_X_add_C r).pow 2 |>.add_of_left (Polynomial.degree_C_le.trans_lt (by
          rw [Polynomial.degree_pow, Polynomial.degree_X_add_C]; norm_num))
        have hFq_deg : Fq.natDegree = 2 := by dsimp only [Fq]; rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_pow_X_add_C]; rw [Polynomial.natDegree_C, Polynomial.natDegree_pow_X_add_C]; norm_num
        have hFq_map : Fq.map (algebraMap ℝ ℂ) = (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
          have hz_sum : z + starRingEnd ℂ z = ((-2 * r : ℝ) : ℂ) := by apply Complex.ext <;> simp [r]; ring
          have hz_prod : z * starRingEnd ℂ z = ((r ^ 2 + b ^ 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [r, b, sq]; ring
          dsimp only [Fq]; rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
          rw [show (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) =
            Polynomial.X ^ 2 - Polynomial.C (z + starRingEnd ℂ z) * Polynomial.X + Polynomial.C (z * starRingEnd ℂ z) by simp only [Polynomial.C_add, Polynomial.C_mul]; ring, hz_sum, hz_prod]
          simp only [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
          push_cast; simp only [Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_ofNat, Polynomial.C_add, Polynomial.C_pow]; ring
        have hconj_ev : PC.eval (starRingEnd ℂ z) = 0 := by
          have h2 : Polynomial.aeval (starRingEnd ℂ z) P = 0 := by change Polynomial.aeval (Complex.conjAe z) P = 0; rw [Polynomial.aeval_algHom_apply Complex.conjAe z, hz_ae, map_zero]
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h2
        have hdvdC : Fq.map (algebraMap ℝ ℂ) ∣ PC := by
          rw [hFq_map]; obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hz
          have hne_z : starRingEnd ℂ z - z ≠ 0 := sub_ne_zero.mpr fun heq => hzim (by have := congrArg Complex.im heq; simp at this; linarith)
          have hR0 : R.eval (starRingEnd ℂ z) = 0 := by
            have := congrArg (Polynomial.eval (starRingEnd ℂ z)) hR; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hconj_ev] at this
            exact (mul_eq_zero.mp this.symm).resolve_left hne_z
          obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr hR0; exact ⟨S, by rw [hR, hRS]; ring⟩
        obtain ⟨Q, hPQ⟩ := (Polynomial.map_dvd_map (algebraMap ℝ ℂ) Complex.ofReal_injective hFq_monic).mp hdvdC
        have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hPQ; exact hP0 hPQ
        have hQ_deg : Q.natDegree ≤ m := by have := congrArg Polynomial.natDegree hPQ; rw [hFq_monic.natDegree_mul' hQ0, hFq_deg] at this; lia
        have hQc0 : Q.coeff 0 ≠ 0 := fun h0 => hc0 (by rw [hPQ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero Q, h0, mul_zero])
        have ihQ := ih Q hQ_deg hQc0 (fun w hw => hP w (by rw [hPQ, map_mul, hw, mul_zero]))
        have hdb : d = 1 ∨ (d : ℝ) * b ^ 2 ≤ r ^ 2 + b ^ 2 := by
          rcases eq_or_lt_of_le hd with rfl | _
          · exact Or.inl rfl
          · right; have hb2 : b ^ 2 ≤ τ ^ 2 * r ^ 2 := by have h1 := pow_le_pow_left₀ (abs_nonneg b) hz_sec.2 2; rw [sq_abs, mul_pow] at h1; simpa [b, r] using h1
            have hd1nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [(by exact_mod_cast hd : (1 : ℝ) ≤ (d : ℝ))]
            nlinarith [mul_le_mul_of_nonneg_left hb2 hd1nn, sq_nonneg r]
        have hFq0 : Fq.coeff 0 ≠ 0 := by dsimp only [Fq]; rw [Polynomial.coeff_zero_eq_eval_zero]; simp; nlinarith [sq_nonneg b]
        rw [hPQ]; exact recipJensenPoly_mul_hyperbolic hd hFq0 hQc0 ((chasse_quadratic_discriminant_iff hr_pos hd).1.mpr hdb) ihQ.1 ihQ.2

/-- **`GRH59b.1c` (Chasse's Polynomial Sector Theorem, All Shifts `0 ≤ n ≤ deg P`):** -/
theorem chasse_polynomial_sector_all_shifts {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 2)
    (P : ℝ[X]) (hc0 : P.coeff 0 ≠ 0) (hP : ∀ z : ℂ, Polynomial.aeval z P = 0 → z ∈ closedLeftSector (Real.tan δ)) :
    ∀ d n : ℕ, 1 ≤ d → (d : ℝ) * Real.sin δ ^ 2 ≤ 1 → n ≤ P.natDegree → IsHyperbolicRealPoly (jensenPoly (polyGamma P) d n) := by
  have hτ : 0 ≤ Real.tan δ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hδ0 hδ1.le
  have hP_strict : ∀ z : ℂ, Polynomial.aeval z P = 0 → z ∈ strictLeftSector (Real.tan δ) := fun z hz =>
    mem_strictLeftSector_of_closed_ne_zero (hP z hz) fun h0 => hc0 (by rw [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hz; exact Complex.ofReal_eq_zero.mp hz)
  intro d n hd hsin hn
  have hder := (convex_closedLeftSector_and_gaussLucas_invariant.2.2 hτ P n hP_strict).1 hn
  have hj := recipJensenPoly_to_jensenPoly (recipJensenPoly_polyGamma_strictSector hτ hd ((sin_sq_le_inv_iff_tan_sq hδ1 (by linarith [Real.pi_pos])).mp hsin)
    (Polynomial.derivative^[n] P).natDegree (Polynomial.derivative^[n] P) le_rfl hder.1 hder.2).1
  have heq : jensenPoly (polyGamma P) d n = jensenPoly (polyGamma (Polynomial.derivative^[n] P)) d 0 := by
    ext k; rw [jensenPoly_coeff, jensenPoly_coeff]; by_cases hk : k ≤ d
    · simp only [hk, ↓reduceIte, zero_add]; congr 1; unfold polyGamma; rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
      have hkn : k + n = n + k := Nat.add_comm k n
      have hdescN : Nat.descFactorial (n + k) n * Nat.factorial k = Nat.factorial (n + k) := by
        have h2 := Nat.choose_mul_factorial_mul_factorial (by lia : k ≤ n + k)
        have h3 := Nat.descFactorial_eq_factorial_mul_choose (n + k) n
        rw [← Nat.choose_symm (by lia : k ≤ n + k), Nat.add_sub_cancel] at h2
        rw [h3]
        calc Nat.factorial n * Nat.choose (n + k) n * Nat.factorial k
            = Nat.choose (n + k) n * Nat.factorial k * Nat.factorial n := by ring
          _ = Nat.factorial (n + k) := h2
      have hdesc : (Nat.descFactorial (n + k) n : ℝ) * (Nat.factorial k : ℝ) = (Nat.factorial (n + k) : ℝ) := by
        exact_mod_cast hdescN
      rw [hkn]
      calc (Nat.factorial (n + k) : ℝ) * P.coeff (n + k)
          = ((Nat.descFactorial (n + k) n : ℝ) * (Nat.factorial k : ℝ)) * P.coeff (n + k) := by rw [← hdesc]
        _ = (Nat.factorial k : ℝ) * ((Nat.descFactorial (n + k) n : ℝ) * P.coeff (n + k)) := by ring
    · simp only [hk, ↓reduceIte]
  rwa [heq]

private lemma extract_one_sector {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (u : ℂ) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g u ≠ 0 ∧ ∀ z, f z = (z - u) ^ m * g z := by
  obtain ⟨p, hp⟩ := hf.analyticAt u
  have hp0 : p ≠ 0 := fun h => hf0 (congrFun ((analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ))) (hp.locally_zero_iff.mpr h)) 0)
  refine ⟨p.order, _, ?_, hp.iterate_dslope_fslope_ne_zero hp0, hp.eq_pow_order_mul_iterate_dslope⟩
  suffices hd : ∀ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g → Differentiable ℂ ((Function.swap dslope u)^[m] g) from hd _ _ hf
  intro m; induction m with | zero => exact fun _ hg => hg | succ m ih => intro g hg; rw [Function.iterate_succ_apply]; exact ih _ (fun z => ((hg.analyticAt z).dslope u).differentiableAt)

private lemma finite_zeros_sector {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (R : ℝ) :
    {z ∈ Metric.closedBall (0 : ℂ) R | f z = 0}.Finite := by
  by_contra hinf
  obtain ⟨u, _, hu⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall (0 : ℂ) R) (Set.sep_subset _ _)
  exact hf0 (congrFun ((analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_frequently_eq (analyticOnNhd_const (v := (0 : ℂ))) ((accPt_iff_frequently_nhdsNE.mp hu).mono fun _ hz => hz.2)) 0)

private lemma continuous_conj_eq_of_ne {g : ℂ → ℂ} (hg : Continuous g) (u w : ℂ)
    (h : ∀ z : ℂ, z ≠ u → z ≠ w → g (starRingEnd ℂ z) = starRingEnd ℂ (g z)) : ∀ z : ℂ, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := fun z => by
  let seq : ℕ → ℂ := fun n => z + (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
  have hlim : Tendsto seq atTop (𝓝 z) := by simpa [seq] using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hinj : Function.Injective seq := fun m n heq => by
    have h1 : (((m + 1 : ℕ) : ℝ)⁻¹) = (((n + 1 : ℕ) : ℝ)⁻¹) := Complex.ofReal_injective (add_left_cancel heq)
    exact Nat.succ_injective (Nat.cast_injective (inv_injective h1))
  let hne : ∀ c : ℂ, ∀ᶠ n in atTop, seq n ≠ c := fun c =>
    if hex : ∃ n₀, seq n₀ = c then Filter.eventually_atTop.mpr ⟨hex.choose + 1, fun n hn h => by have := hinj (h.trans hex.choose_spec.symm); lia⟩
    else Eventually.of_forall fun n h => hex ⟨n, h⟩
  exact tendsto_nhds_unique (((hg.comp Complex.continuous_conj).continuousAt.tendsto.comp hlim).congr' ((hne u).and (hne w) |>.mono fun n hn => h (seq n) hn.1 hn.2))
    ((Complex.continuous_conj.comp hg).continuousAt.tendsto.comp hlim)

private lemma strip_sector_card {τ : ℝ} (_hτ : 0 ≤ τ) {R : ℝ} :
    ∀ (k : ℕ) (s : Finset ℂ), s.card ≤ k → (∀ z ∈ s, starRingEnd ℂ z ∈ s ∧ z ∈ closedLeftSector τ ∧ z ≠ 0 ∧ ‖z‖ ≤ R) →
      ∀ (f : ℂ → ℂ), Differentiable ℂ f → f 0 ≠ 0 → (∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) →
      ∃ (P : ℝ[X]) (g : ℂ → ℂ), Differentiable ℂ g ∧ P.coeff 0 = 1 ∧ (∀ z : ℂ, Polynomial.aeval z P = 0 → z ∈ closedLeftSector τ) ∧
        (∀ z ∈ s, g z ≠ 0) ∧ (∀ z, f z = Polynomial.aeval z P * g z) ∧ (∀ z : ℂ, 2 * R ≤ ‖z‖ → 1 ≤ ‖Polynomial.aeval z P‖) := by
  intro k; induction k with
  | zero => intro s hs _ f hf _ _; obtain rfl : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs); exact ⟨1, f, hf, by simp, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro s hs haddr f hf hf0 hsymm
    rcases s.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · exact ⟨1, f, hf, by simp, by simp, by simp, by simp, by simp⟩
    · obtain ⟨hu_conj, hu_sec, hu_ne, hu_R⟩ := haddr u hu
      have hfactor_bd : ∀ (v : ℂ), v ≠ 0 → ‖v‖ ≤ R → ∀ z : ℂ, 2 * R ≤ ‖z‖ → 1 ≤ ‖1 - v⁻¹ * z‖ := fun v hv hvR z hzR => by
        have htri := norm_sub_norm_le z v; rw [norm_sub_rev, show v - z = v * (1 - v⁻¹ * z) by field_simp [hv], norm_mul] at htri
        by_contra! hlt; nlinarith [mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hv)]
      by_cases hu_im : u.im = 0
      · have huc : (u.re : ℂ) = u := Complex.ext rfl hu_im.symm
        obtain ⟨m, g, hg, hgu, hfg⟩ := extract_one_sector hf hf0 u
        have hg0 : g 0 ≠ 0 := fun h => hf0 (by rw [hfg, h, mul_zero])
        have hg_symm : ∀ z : ℂ, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := continuous_conj_eq_of_ne hg.continuous u u fun z hzu _ => by
          have h1 := hfg (starRingEnd ℂ z); have h2 := congrArg (starRingEnd ℂ) (hfg z); rw [hsymm z] at h1; rw [h1, map_mul, map_pow, map_sub] at h2
          have hsu : starRingEnd ℂ u = u := Complex.ext (by simp) (by simp [hu_im]); rw [hsu] at h2
          exact mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr fun h => hzu (by have := congrArg (starRingEnd ℂ) h; simpa [hsu] using this))) h2
        obtain ⟨Q, v, hv, hQc, hQr, hvS, hgv, hQb⟩ := ih (s.erase u) (by have := Finset.card_erase_lt_of_mem hu; lia)
          (fun z hz => by obtain ⟨hzu, hzs⟩ := Finset.mem_erase.mp hz; obtain ⟨hzc, hzsec, hzne, hzR⟩ := haddr z hzs
                          exact ⟨Finset.mem_erase.mpr ⟨fun he => hzu (by have := congrArg (starRingEnd ℂ) he; simpa [Complex.ext_iff, hu_im] using this), hzc⟩, hzsec, hzne, hzR⟩)
          g hg hg0 hg_symm
        let A : ℝ[X] := 1 - Polynomial.C (u.re)⁻¹ * Polynomial.X
        have hAe : ∀ z : ℂ, Polynomial.aeval z A = 1 - u⁻¹ * z := fun z => by
          simp only [A, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
          rw [Complex.ofReal_inv, huc]
        have hscale : ∀ z : ℂ, Polynomial.aeval z A * (-u) = z - u := fun z => by rw [hAe]; field_simp [hu_ne]; ring
        refine ⟨A ^ m * Q, fun z => (-u) ^ m * v z, (differentiable_const _).mul hv, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero Q, hQc]; simp [A]
        · intro z hz; rw [map_mul, map_pow] at hz; rcases mul_eq_zero.mp hz with hA0 | hQ0
          · have h1 := hscale z; rw [eq_zero_of_pow_eq_zero hA0, zero_mul] at h1; rwa [sub_eq_zero.mp h1.symm]
          · exact hQr z hQ0
        · intro z hz; refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hu_ne)) ?_
          by_cases hzu : z = u
          · subst hzu; exact fun h => hgu (by rw [hgv, h, mul_zero])
          · exact hvS z (Finset.mem_erase.mpr ⟨hzu, hz⟩)
        · intro z; rw [hfg, hgv, map_mul, map_pow, ← hscale, mul_pow]; ring
        · intro z hz; rw [map_mul, map_pow, norm_mul, norm_pow]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by rw [hAe]; exact hfactor_bd u hu_ne hu_R z hz)) (hQb z hz)
      · let w : ℂ := starRingEnd ℂ u; have hwu : w ≠ u := fun h => hu_im (by have := congrArg Complex.im h; simp [w] at this; linarith)
        obtain ⟨m, g₁, hg₁, hg₁u, hfg₁⟩ := extract_one_sector hf hf0 u
        obtain ⟨m₂, g, hg, hgw, hg₁g⟩ := extract_one_sector hg₁ (fun h => hf0 (by rw [hfg₁, h, mul_zero])) w
        have hg0 : g 0 ≠ 0 := fun h => hf0 (by rw [hfg₁, hg₁g, h, mul_zero, mul_zero])
        let h_rhs : ℂ → ℂ := fun z => starRingEnd ℂ (g₁ (starRingEnd ℂ z))
        have hh_cont : Continuous h_rhs := Complex.continuous_conj.comp (hg₁.continuous.comp Complex.continuous_conj)
        have heq_f : ∀ z : ℂ, (z - u) ^ m * (z - w) ^ m₂ * g z = (z - w) ^ m * h_rhs z := fun z => by
          have h1 : f z = (z - u) ^ m * ((z - w) ^ m₂ * g z) := by rw [hfg₁, hg₁g]
          have h2 : f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := by
            have := congrArg (starRingEnd ℂ) (hsymm z)
            rw [Complex.conj_conj] at this; exact this.symm
          rw [hfg₁ (starRingEnd ℂ z), map_mul, map_pow, map_sub, Complex.conj_conj] at h2
          change f z = (z - w) ^ m * h_rhs z at h2; linear_combination h2 - h1
        have hm_eq : m₂ = m := by
          let seq : ℕ → ℂ := fun n => w + (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
          have hlim : Tendsto seq atTop (𝓝 w) := by simpa [seq] using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          have hne : ∀ n : ℕ, seq n ≠ w := fun n he => by
            have h0 : (((n + 1 : ℕ) : ℝ)⁻¹) = 0 := Complex.ofReal_injective (by simpa [seq] using sub_eq_zero.mpr he)
            exact absurd h0 (inv_ne_zero (Nat.cast_pos.mpr (Nat.succ_pos n)).ne')
          rcases lt_trichotomy m₂ m with hlt | rfl | hgt
          · exfalso
            have heq_w := tendsto_nhds_unique ((((continuous_id.sub continuous_const).pow m).mul hg.continuous).continuousAt.tendsto.comp hlim |>.congr fun n =>
              mul_left_cancel₀ (pow_ne_zero m₂ (sub_ne_zero.mpr (hne n))) (by
                calc (seq n - w) ^ m₂ * ((seq n - u) ^ m * g (seq n)) = (seq n - u) ^ m * (seq n - w) ^ m₂ * g (seq n) := by ring
                  _ = (seq n - w) ^ m * h_rhs (seq n) := heq_f (seq n)
                  _ = (seq n - w) ^ m₂ * ((seq n - w) ^ (m - m₂) * h_rhs (seq n)) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]))
              ((((continuous_id.sub continuous_const).pow (m - m₂)).mul hh_cont).continuousAt.tendsto.comp hlim)
            have hzero : ((fun z : ℂ => (z - w) ^ (m - m₂) * h_rhs z)) w = 0 := by
              dsimp only; rw [sub_self, zero_pow (by lia : m - m₂ ≠ 0), zero_mul]
            have heq0 : (w - u) ^ m * g w = 0 := by simpa [w] using heq_w.trans hzero
            exact (mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hwu)) hgw) heq0
          · rfl
          · exfalso
            have heq_w := tendsto_nhds_unique (((((continuous_id.sub continuous_const).pow m).mul ((continuous_id.sub continuous_const).pow (m₂ - m))).mul hg.continuous).continuousAt.tendsto.comp hlim |>.congr fun n =>
              mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr (hne n))) (by
                calc (seq n - w) ^ m * ((seq n - u) ^ m * (seq n - w) ^ (m₂ - m) * g (seq n)) = (seq n - u) ^ m * (seq n - w) ^ m₂ * g (seq n) := by
                      rw [← mul_assoc]; congr 1; rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hgt.le]
                  _ = (seq n - w) ^ m * h_rhs (seq n) := heq_f (seq n))) (hh_cont.continuousAt.tendsto.comp hlim)
            have hzero : ((fun z : ℂ => (z - u) ^ m * (z - w) ^ (m₂ - m) * g z)) w = 0 := by
              dsimp only; rw [sub_self, zero_pow (by lia : m₂ - m ≠ 0), mul_zero, zero_mul]
            exact (by simp [h_rhs, w, hg₁u] : h_rhs w ≠ 0) (hzero.symm.trans (by simpa [w] using heq_w)).symm
        rcases hm_eq with rfl
        have hg_symm : ∀ z : ℂ, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := continuous_conj_eq_of_ne hg.continuous u w fun z hzu hzw => by
          have h1 : (z - u) ^ m₂ * g z = h_rhs z := mul_left_cancel₀ (pow_ne_zero m₂ (sub_ne_zero.mpr hzw)) (by
            calc (z - w) ^ m₂ * ((z - u) ^ m₂ * g z) = (z - u) ^ m₂ * (z - w) ^ m₂ * g z := by ring
              _ = (z - w) ^ m₂ * h_rhs z := heq_f z)
          have h2 := congrArg (starRingEnd ℂ) h1; rw [map_mul, map_pow, map_sub] at h2
          dsimp only [h_rhs] at h2; rw [Complex.conj_conj] at h2
          change (starRingEnd ℂ z - w) ^ m₂ * starRingEnd ℂ (g z) = g₁ (starRingEnd ℂ z) at h2; rw [hg₁g] at h2
          exact mul_left_cancel₀ (pow_ne_zero m₂ (sub_ne_zero.mpr fun h => hzu (by have := congrArg (starRingEnd ℂ) h; simpa [w] using this))) h2.symm
        obtain ⟨Q, v, hv, hQc, hQr, hvS, hgv, hQb⟩ := ih ((s.erase u).erase w)
          (by have := Finset.card_erase_lt_of_mem hu; have : ((s.erase u).erase w).card ≤ (s.erase u).card := Finset.card_erase_le; lia)
          (fun z hz => by obtain ⟨hzw, hz'⟩ := Finset.mem_erase.mp hz; obtain ⟨hzu, hzs⟩ := Finset.mem_erase.mp hz'
                          obtain ⟨hzc, hzsec, hzne, hzR⟩ := haddr z hzs
                          exact ⟨Finset.mem_erase.mpr ⟨fun he => hzu (by have := congrArg (starRingEnd ℂ) he; simpa [w] using this),
                            Finset.mem_erase.mpr ⟨fun he => hzw (by have := congrArg (starRingEnd ℂ) he; simpa [w] using this), hzc⟩⟩, hzsec, hzne, hzR⟩)
          g hg hg0 hg_symm
        let B : ℝ[X] := 1 - Polynomial.C (2 * u.re / Complex.normSq u) * Polynomial.X + Polynomial.C (Complex.normSq u)⁻¹ * Polynomial.X ^ 2
        have hw_ne : w ≠ 0 := fun h => hu_ne (by have := congrArg (starRingEnd ℂ) h; simpa [w] using this)
        have hBe : ∀ z : ℂ, Polynomial.aeval z B = (1 - u⁻¹ * z) * (1 - w⁻¹ * z) := fun z => by
          have huw : u * w = (Complex.normSq u : ℂ) := by apply Complex.ext <;> simp [w, Complex.normSq_apply]; ring
          have hsum : u⁻¹ + w⁻¹ = ((2 * u.re / Complex.normSq u : ℝ) : ℂ) := by
            have huw_add : u + w = ((2 * u.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [w]; ring
            rw [Complex.ofReal_div]
            field_simp [hu_ne, hw_ne, Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hu_ne).ne']
            rw [add_comm w u, huw, huw_add]; push_cast; ring
          have hprod : u⁻¹ * w⁻¹ = ((Complex.normSq u)⁻¹ : ℂ) := by rw [← mul_inv, huw]
          simp only [B, map_add, map_sub, map_one, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
          rw [Complex.ofReal_inv, ← hsum, ← hprod]; ring
        have hscaleB : ∀ z : ℂ, Polynomial.aeval z B * (u * w) = (z - u) * (z - w) := fun z => by rw [hBe]; field_simp [hu_ne, hw_ne]; ring
        refine ⟨B ^ m₂ * Q, fun z => (u * w) ^ m₂ * v z, (differentiable_const _).mul hv, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero Q, hQc]; simp [B]
        · intro z hz; rw [map_mul, map_pow] at hz; rcases mul_eq_zero.mp hz with hB0 | hQ0
          · have h1 := hscaleB z; rw [eq_zero_of_pow_eq_zero hB0, zero_mul] at h1
            rcases mul_eq_zero.mp h1.symm with hzu | hzw
            · rwa [sub_eq_zero.mp hzu]
            · rw [sub_eq_zero.mp hzw]; exact (haddr w hu_conj).2.1
          · exact hQr z hQ0
        · intro z hz; refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero hu_ne hw_ne)) ?_
          by_cases hzw : z = w
          · subst hzw; exact fun h => hgw (by rw [hgv, h, mul_zero])
          · by_cases hzu : z = u
            · subst hzu; exact fun h => hg₁u (by rw [hg₁g, hgv, h, mul_zero, mul_zero])
            · exact hvS z (Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩)
        · intro z; calc f z = ((z - u) * (z - w)) ^ m₂ * (Polynomial.aeval z Q * v z) := by rw [hfg₁, hg₁g, hgv, mul_pow]; ring
            _ = (Polynomial.aeval z B * (u * w)) ^ m₂ * (Polynomial.aeval z Q * v z) := by rw [hscaleB]
            _ = Polynomial.aeval z (B ^ m₂ * Q) * ((u * w) ^ m₂ * v z) := by rw [map_mul, map_pow, mul_pow]; ring
        · intro z hz; rw [map_mul, map_pow, norm_mul, norm_pow]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by
            rw [hBe, norm_mul]; exact one_le_mul_of_one_le_of_one_le (hfactor_bd u hu_ne hu_R z hz) (hfactor_bd w hw_ne (by simpa [w, Complex.norm_conj] using hu_R) z hz))) (hQb z hz)

/-- **`GRH59b.1d` (Sector Zero-Peeling Polynomial Approximation on `ball 0 1`):** -/
theorem exists_sector_polynomial_limit {τ : ℝ} (hτ : 0 ≤ τ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 1) (hsymm : ∀ z : ℂ, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) (hloc : ∀ z : ℂ, f z = 0 → z ∈ closedLeftSector τ)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ z ∈ Metric.sphere (0 : ℂ) (2 * R), ‖f z‖ ≤ Real.exp (ε * R)) :
    ∃ P : ℕ → ℝ[X], (∀ k, (P k).coeff 0 = 1) ∧ (∀ k (z : ℂ), Polynomial.aeval z (P k) = 0 → z ∈ closedLeftSector τ) ∧
      TendstoUniformlyOn (fun k (z : ℂ) => Polynomial.aeval z (P k)) f atTop (Metric.ball 0 1) := by
  have h0 : f 0 ≠ 0 := by simp [hf0]
  have hrow (k : ℕ) : ∃ P : ℝ[X], P.coeff 0 = 1 ∧ (∀ z : ℂ, Polynomial.aeval z P = 0 → z ∈ closedLeftSector τ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Polynomial.aeval z P - f z‖ ≤ 2 * ‖f z‖ * (1 / ((k : ℝ) + 1)) := by
    let t : ℝ := 1 / ((k : ℝ) + 1); have ht : 0 < t := by positivity
    obtain ⟨R, hR, hbound⟩ := hgrowth (t / 4) (by positivity); have hR_pos : 0 < R := by linarith
    let zeros := (finite_zeros_sector hf h0 R).toFinset
    obtain ⟨P, g, hg, hc, hrts, hgz, hfg, hp⟩ := strip_sector_card hτ zeros.card zeros le_rfl (fun z hz => by
      obtain ⟨hzR, hz0⟩ := (finite_zeros_sector hf h0 R).mem_toFinset.mp hz
      exact ⟨(finite_zeros_sector hf h0 R).mem_toFinset.mpr ⟨by simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using hzR,
        by rw [hsymm z, hz0, map_zero]⟩, hloc z hz0, fun e => h0 (e ▸ hz0), mem_closedBall_zero_iff.mp hzR⟩) f hf h0 hsymm
    have hg0 : g 0 = 1 := by have heq := hfg 0; simpa [hf0, ← Polynomial.coeff_zero_eq_aeval_zero', hc] using heq.symm
    have hnz (z : ℂ) (hz : z ∈ Metric.ball 0 R) : g z ≠ 0 := fun hzero =>
      hgz z ((finite_zeros_sector hf h0 R).mem_toFinset.mpr ⟨Metric.ball_subset_closedBall hz, by rw [hfg, hzero, mul_zero]⟩) hzero
    have hg_bound (z : ℂ) (hz : z ∈ Metric.ball 0 R) : ‖g z‖ ≤ Real.exp ((t / 4) * R) :=
      Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball (f := g) (U := Metric.ball 0 (2 * R)) ⟨hg.differentiableOn, hg.continuous.continuousOn⟩
        (fun w hw => by rw [frontier_ball 0 (by positivity : 2 * R ≠ 0)] at hw; have hle := hbound w hw; rw [hfg, norm_mul] at hle
                        exact (le_mul_of_one_le_left (norm_nonneg _) (hp w (mem_sphere_zero_iff_norm.mp hw).ge)).trans hle)
        (subset_closure (Metric.ball_subset_ball (by linarith : R ≤ 2 * R) hz))
    obtain ⟨L, hL0, hdL⟩ := (((hg.differentiableOn (s := Metric.ball 0 R)).deriv Metric.isOpen_ball).div hg.differentiableOn hnz).isExactOn_ball.with_val_at 0 0
    have he (z : ℂ) (hz : z ∈ Metric.ball 0 R) : g z = Complex.exp (L z) := by
      let v := fun w => g w * Complex.exp (-L w)
      have hdv (w : ℂ) (hw : w ∈ Metric.ball 0 R) : HasDerivAt v 0 w := by convert (hg w).hasDerivAt.mul (hdL w hw).neg.cexp using 1; simp only [Pi.div_apply]; field_simp [hnz w hw]; ring
      have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
        (fun w hw => (hdv w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hdv w hw).deriv) hz (Metric.mem_ball_self hR_pos)
      have hv1 : g z * Complex.exp (-L z) = 1 := by simpa [v, hg0, hL0] using hconst
      simpa [mul_assoc, ← Complex.exp_add] using congrArg (· * Complex.exp (L z)) hv1
    refine ⟨P, hc, hrts, fun z hz => ?_⟩
    have hz1 := mem_ball_zero_iff.mp hz; have hzR : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
    have hBC : ‖L z‖ ≤ 2 * (t / 4 * R) * ‖z‖ / (R - ‖z‖) := Complex.borelCaratheodory_zero (mul_pos (div_pos ht (by norm_num)) hR_pos)
      (fun w hw => (hdL w hw).differentiableAt.differentiableWithinAt) (fun w hw => by have h := hg_bound w hw; rwa [he w hw, Complex.norm_exp, Real.exp_le_exp] at h) hR_pos hzR hL0
    have hLt : ‖L z‖ ≤ t := hBC.trans (by
      rw [div_le_iff₀ (by linarith)]
      calc 2 * (t / 4 * R) * ‖z‖ ≤ 2 * (t / 4 * R) * 1 := by gcongr
        _ ≤ t * (R - ‖z‖) := by nlinarith [mul_nonneg ht.le (show 0 ≤ R / 2 - ‖z‖ by linarith)])
    have hterm := Complex.norm_exp_sub_one_le (by rw [norm_neg]; exact hLt.trans ((div_le_one (by positivity : 0 < (k : ℝ) + 1)).mpr (by simp)))
    rw [norm_neg] at hterm; rw [show Polynomial.aeval z P - f z = f z * (Complex.exp (-L z) - 1) by rw [hfg, he z hzR, mul_sub, mul_assoc, ← Complex.exp_add]; simp, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hterm.trans (by linarith : 2 * ‖L z‖ ≤ 2 * t)) (norm_nonneg (f z))]
  choose P hc hr hp using hrow
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨P, hc, hr, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  have hlim : Tendsto (fun k : ℕ => 2 * C * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := 2 * C)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually_lt_const hε] with k hk z hz; rw [dist_comm, dist_eq_norm]
  exact (hp k z hz).trans_lt ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC z (Metric.ball_subset_closedBall hz)) (by norm_num)) (by positivity)).trans_lt hk)

private lemma deriv_coeffs_tendsto_of_local_limit {γ : ℕ → ℝ} (hsum : Summable (fun k : ℕ => |γ k| / (Nat.factorial k : ℝ)))
    (P : ℕ → ℝ[X]) (hlim : TendstoLocallyUniformlyOn (fun i (z : ℂ) => Polynomial.aeval z (P i)) (jensenLimitFn γ) atTop (Metric.ball 0 1)) :
    ∀ k : ℕ, Tendsto (fun i => polyGamma (P i) k) atTop (𝓝 (γ k)) := by
  have hder (k : ℕ) : TendstoLocallyUniformlyOn (fun i (z : ℂ) => Polynomial.aeval z (Polynomial.derivative^[k] (P i)))
      (iteratedDeriv k (jensenLimitFn γ)) atTop (Metric.ball 0 1) := by
    induction k with
    | zero => simpa using hlim
    | succ k ih =>
      have hd := ih.deriv (Eventually.of_forall fun i => (Polynomial.derivative^[k] (P i)).differentiable_aeval.differentiableOn) Metric.isOpen_ball
      have hfun (i : ℕ) : deriv (fun z : ℂ => Polynomial.aeval z (Polynomial.derivative^[k] (P i))) =
          (fun z : ℂ => Polynomial.aeval z (Polynomial.derivative (Polynomial.derivative^[k] (P i)))) := funext fun z => Polynomial.deriv_aeval (x := z) _
      simpa only [iteratedDeriv_succ, Function.comp_def, Function.iterate_succ_apply', hfun] using hd
  have hder0 : ∀ k : ℕ, iteratedDeriv k (jensenLimitFn γ) 0 = (γ k : ℂ) := fun k => by
    let c : ℕ → ℂ := fun j => (γ j : ℂ) / (j.factorial : ℂ); let p := FormalMultilinearSeries.ofScalars ℂ c
    have hr : (1 : ENNReal) ≤ p.radius := p.le_radius_of_summable (r := (1 : NNReal)) (by simpa [p, c, FormalMultilinearSeries.ofScalars_norm, norm_div] using hsum)
    have heq : p.sum = jensenLimitFn γ := funext fun z => FormalMultilinearSeries.ofScalars_sum_eq c z
    have hp : HasFPowerSeriesAt (jensenLimitFn γ) p 0 := by rw [← heq]; exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)).hasFPowerSeriesAt
    have hc := congrArg (fun t : FormalMultilinearSeries ℂ ℂ ℂ => t.coeff k) (hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt)
    simp only [p, FormalMultilinearSeries.coeff_ofScalars, c] at hc; exact (div_left_inj₀ (by exact_mod_cast k.factorial_ne_zero)).mp hc.symm
  intro k; have hc := (hder k).tendsto_at (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)); rw [hder0 k] at hc
  have heq (i : ℕ) : Polynomial.aeval (0 : ℂ) (Polynomial.derivative^[k] (P i)) = (polyGamma (P i) k : ℂ) := by
    rw [← Polynomial.coeff_zero_eq_aeval_zero', Polynomial.coeff_iterate_derivative]; simp [polyGamma, Nat.descFactorial_self, nsmul_eq_mul]
  simp only [heq] at hc; exact_mod_cast (Complex.continuous_re.tendsto _).comp hc

/-- **`GRH59b.1e` (Chasse's Genus-0 Entire Limit Sector Theorem, All Shifts `n ≥ 0`):** -/
theorem chasse_entire_limit_sector_all_shifts {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 2)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ≠ 0) (hsum : Summable (fun k : ℕ => |γ k| / (Nat.factorial k : ℝ)))
    (P : ℕ → ℝ[X]) (hconst : ∀ i, (P i).coeff 0 ≠ 0) (hsec : ∀ i (z : ℂ), Polynomial.aeval z (P i) = 0 → z ∈ closedLeftSector (Real.tan δ))
    (hlim : TendstoLocallyUniformlyOn (fun i (z : ℂ) => Polynomial.aeval z (P i)) (jensenLimitFn γ) atTop (Metric.ball 0 1)) :
    ∀ d n : ℕ, 1 ≤ d → (d : ℝ) * Real.sin δ ^ 2 ≤ 1 → IsHyperbolicRealPoly (jensenPoly γ d n) := by
  have hcoeff := deriv_coeffs_tendsto_of_local_limit hsum P hlim; intro d n hd hsin
  have hn := jensenPoly_ne_zero_and_natDegree (γ := γ) (d := d) (n := n) (hγ (n + d))
  have hev_n : ∀ᶠ i in atTop, n ≤ (P i).natDegree := by
    filter_upwards [(hcoeff n).eventually (Metric.ball_mem_nhds (γ n) (abs_pos.mpr (hγ n)))] with i hi
    have hne0 : polyGamma (P i) n ≠ 0 := fun h0 => by rw [Real.dist_eq, h0, zero_sub, abs_neg] at hi; exact lt_irrefl _ hi
    exact Polynomial.le_natDegree_of_ne_zero fun h0 => hne0 (by simp [polyGamma, h0])
  apply hurwitz_poly_of_coeff_tendsto (P_seq := fun i => jensenPoly (polyGamma (P i)) d n) (D := d)
    (fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by simp [jensenPoly_coeff, not_le.mpr hm]) hn.2.le hn.1
  · intro k hk; simp only [jensenPoly_coeff, hk, ↓reduceIte]; exact tendsto_const_nhds.mul (hcoeff (n + k))
  · exact hev_n.mono fun i hi => chasse_polynomial_sector_all_shifts hδ0 hδ1 (P i) (hconst i) (hsec i) d n hd hsin hi

end

#print axioms convex_closedLeftSector_and_gaussLucas_invariant
#print axioms chasse_quadratic_discriminant_iff
#print axioms chasse_polynomial_sector_all_shifts
#print axioms exists_sector_polynomial_limit
#print axioms chasse_entire_limit_sector_all_shifts

end ExactFlickerTheorem.RiemannHypothesis.Research.ChasseSectorTheoremEngine
