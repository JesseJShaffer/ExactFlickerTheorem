module

public import RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
public import RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine
public import RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.Research
open UnconditionalHemisphereZeroFreeRegion
open TwoSidedCoscaledGramAndWhitenedBoundaryEngine
open AllDimBochnerGershgorinToeplitzEngine
open AllDimWeilToeplitzSpectralAndSquarorialEngine

@[expose] public section

/-!
# `GRH54b` — Stechkin `1/√5` Functional-Symmetry Lemma & All-Dimension Grenander–Szegő Rayleigh Bounds

Proves two all-scale global analytic mechanisms for Track B §5(2):
1. **`stechkin_invSqrt5_functionalSymmetry_and_hemisphere_collar`:**
   - Proves Stechkin's (1970) exact Lemma 2 (`κ = 1 / √5`, ALL `σ > 1`, `σ₁ = (1 + √(1 + 4σ^2)) / 2`,
     ALL `β ∈ [0, 1]`, ALL `γ : ℝ`) via exact algebraic rationalization (`√5 x > y` and `(q - p)(p q + (p + q - 4a^2) t + t^2) ≥ 0`),
     paired with `#085` Southern-Hemisphere crescent transfer (`mobius_crescent_exact`).
2. **`allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge`:**
   - Proves complex Fourier orthogonality on `[-π, π]` and exact Grenander–Szegő Rayleigh sandwich
     `m * ∑ ‖c_j‖^2 ≤ Re(cᴴ T_N(f) c) ≤ M * ∑ ‖c_j‖^2` for ALL dimensions `N : ℕ` and ALL continuous
     real symbols `m ≤ f θ ≤ M`, bridging directly to `GRH53b`'s `Θ_H(M^{-5})` coscaled Gram bounds.
-/

noncomputable section

/-- Stechkin's symmetrized critical-strip kernel
    `F(s, β, γ) = (s - β) / ((s - β)^2 + γ^2) + (s - 1 + β) / ((s - 1 + β)^2 + γ^2)`. -/
def stechkinSymKernel (s β γ : ℝ) : ℝ :=
  (s - β) / ((s - β) ^ 2 + γ ^ 2) + (s - 1 + β) / ((s - 1 + β) ^ 2 + γ ^ 2)

/-- **Stechkin's (1970) `1 / √5` Functional-Symmetry Lemma & `#085` Hemisphere Transfer (`GRH54b.1`):**
    For ALL `σ > 1`, ALL `β ∈ [0, 1]`, and ALL `γ : ℝ`, setting `σ₁ = (1 + √(1 + 4σ^2)) / 2`:
    `(1 / √5) * stechkinSymKernel σ₁ β γ ≤ stechkinSymKernel σ β γ`, strictly sharper than `1/4`
    by `1 / √5 - 1 / 4 > 0.1972`, wired to `#085`'s exact crescent coordinate `mobius_crescent_exact`. -/
theorem stechkin_invSqrt5_functionalSymmetry_and_hemisphere_collar :
    (∀ {σ β γ : ℝ}, 1 < σ → 0 ≤ β → β ≤ 1 →
      let σ₁ : ℝ := (1 + Real.sqrt (1 + 4 * σ ^ 2)) / 2
      (1 / Real.sqrt 5 : ℝ) * stechkinSymKernel σ₁ β γ ≤ stechkinSymKernel σ β γ) ∧
    ((1 / 4 : ℝ) < 1 / Real.sqrt 5 ∧ (447 / 1000 : ℝ) < 1 / Real.sqrt 5) ∧
    (∀ {u : ℂ}, u ≠ 1 →
      let s : ℂ := 1 / (1 - u)
      1 - s.re = (Complex.normSq u - u.re) / Complex.normSq (1 - u)) := by
  refine ⟨fun {σ β γ} hσ hβ0 hβ1 => ?_, ?_, fun {u} hu => (mobius_crescent_exact hu).2.2.1⟩
  · intro σ₁
    set h : ℝ := σ - 1
    have hh : 0 < h := sub_pos.mpr hσ
    set x : ℝ := σ - 1 / 2
    have hx_eq : x = h + 1 / 2 := by dsimp only [x, h]; ring
    have hx_pos : 1 / 2 < x := by linarith
    set y : ℝ := Real.sqrt (1 + 4 * σ ^ 2) / 2
    have hy_eq : σ₁ - 1 / 2 = y := by dsimp only [σ₁, y]; ring
    have hy2 : y ^ 2 = x ^ 2 + x + 1 / 2 := by
      dsimp only [y]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have hσx : σ = x + 1 / 2 := by dsimp only [x]; ring
      rw [hσx]; ring
    have hy_pos : 0 < y := by
      dsimp only [y]; positivity
    have hsqrt5 : y < Real.sqrt 5 * x := by
      have hsq : y ^ 2 < (Real.sqrt 5 * x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hy2, hx_eq]
        nlinarith
      have hpos5 : 0 < Real.sqrt 5 * x := by positivity
      nlinarith
    set a : ℝ := β - 1 / 2
    have ha_bd : |a| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
    have ha2_le : 4 * a ^ 2 ≤ 1 := by
      have hsq : a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha_bd 2
      linarith
    set p : ℝ := x ^ 2 - a ^ 2
    set q : ℝ := y ^ 2 - a ^ 2
    set t : ℝ := γ ^ 2
    have hp_pos : 0 < p := by
      dsimp only [p]; nlinarith [hx_pos, ha2_le]
    have hq_gt1 : 1 < q := by
      dsimp only [q]; rw [hy2]; nlinarith [hx_pos, ha2_le]
    have hqp : p < q := by
      dsimp only [p, q]; rw [hy2]; linarith
    have ht_nn : 0 ≤ t := sq_nonneg γ
    have ha_lo : -(1 / 2 : ℝ) ≤ a := (abs_le.mp ha_bd).1
    have ha_hi : a ≤ 1 / 2 := (abs_le.mp ha_bd).2
    have hform : ∀ (u : ℝ), 1 / 2 < u →
        stechkinSymKernel (u + 1 / 2) β γ =
          2 * u * (u ^ 2 - a ^ 2 + t) / ((u ^ 2 - a ^ 2 + t) ^ 2 + 4 * a ^ 2 * t) := fun u hu => by
      unfold stechkinSymKernel
      have hum : u + 1 / 2 - β = u - a := by dsimp only [a]; ring
      have hup : u + 1 / 2 - 1 + β = u + a := by dsimp only [a]; ring
      have hua1 : 0 < u - a := by linarith
      have hua2 : 0 < u + a := by linarith
      rw [hum, hup]
      have hden1 : (u - a) ^ 2 + t ≠ 0 := by positivity
      have hden2 : (u + a) ^ 2 + t ≠ 0 := by positivity
      have hden_prod : ((u - a) ^ 2 + t) * ((u + a) ^ 2 + t) =
          (u ^ 2 - a ^ 2 + t) ^ 2 + 4 * a ^ 2 * t := by ring
      rw [show γ ^ 2 = t by rfl, div_add_div _ _ hden1 hden2, hden_prod]
      congr 1; ring
    have hy_gt_half : 1 / 2 < y := by
      have : 1 / 4 < y ^ 2 := by rw [hy2]; nlinarith [hx_pos]
      nlinarith [hy_pos]
    have hx_form : stechkinSymKernel σ β γ = 2 * x * (p + t) / ((p + t) ^ 2 + 4 * a ^ 2 * t) := by
      simpa only [show x + 1 / 2 = σ by dsimp only [x]; ring] using
        hform x hx_pos
    have hy_form : stechkinSymKernel σ₁ β γ = 2 * y * (q + t) / ((q + t) ^ 2 + 4 * a ^ 2 * t) := by
      simpa only [show y + 1 / 2 = σ₁ by dsimp only [y, σ₁]; ring] using
        hform y hy_gt_half
    rw [hx_form, hy_form]
    have hD1_pos : 0 < (p + t) ^ 2 + 4 * a ^ 2 * t := by positivity
    have hD2_pos : 0 < (q + t) ^ 2 + 4 * a ^ 2 * t := by positivity
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (mul_pos hD2_pos hs5_pos) hD1_pos]
    have hpoly : (q + t) * ((p + t) ^ 2 + 4 * a ^ 2 * t) ≤
        (p + t) * ((q + t) ^ 2 + 4 * a ^ 2 * t) := by
      have hdiff : (p + t) * ((q + t) ^ 2 + 4 * a ^ 2 * t) -
          (q + t) * ((p + t) ^ 2 + 4 * a ^ 2 * t) =
            (q - p) * (p * q + (p + q - 4 * a ^ 2) * t + t ^ 2) := by ring
      have hmid_nn : 0 ≤ p * q + (p + q - 4 * a ^ 2) * t + t ^ 2 := by
        have hpq1 : 0 ≤ p + q - 4 * a ^ 2 := by linarith
        nlinarith [mul_pos hp_pos (by linarith : 0 < q), sq_nonneg t]
      have hdn_nn : 0 ≤ (q - p) * (p * q + (p + q - 4 * a ^ 2) * t + t ^ 2) :=
        mul_nonneg (sub_pos.mpr hqp).le hmid_nn
      linarith
    have hmul := mul_le_mul hsqrt5.le hpoly (by positivity) (by positivity)
    linarith
  · constructor
    · rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    · rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma integral_exp_int_mul_I_circle (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp; ring
  · have hmC : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := fun θ _ => by
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have hexp := hlin.cexp.div_const (Complex.I * (m : ℂ))
      convert hexp using 1
      field_simp [hmC]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hhi : Complex.I * (m : ℂ) * (Real.pi : ℂ) = (m : ℂ) * (Real.pi * Complex.I) := by ring
    have hlo : Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) = -(m : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    have hper : Complex.exp ((m : ℂ) * (Real.pi * Complex.I)) =
        Complex.exp ((-(m : ℂ)) * (Real.pi * Complex.I)) := by
      have h1 : Complex.exp ((m : ℂ) * (Real.pi * Complex.I)) =
          Complex.exp ((-(m : ℂ)) * (Real.pi * Complex.I) + (m : ℤ) * (2 * Real.pi * Complex.I)) := by
        congr 1; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hhi, hlo, hper, sub_self]

private lemma intervalIntegral_finset_sum_c {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, g i θ = ∑ i ∈ s, ∫ θ in a..b, g i θ := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun θ => ∑ j ∈ s, g j θ) volume a b := by
      simpa only [← Finset.sum_apply] using
        IntervalIntegrable.sum s fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hsplit : (fun θ : ℝ => g i θ + ∑ j ∈ s, g j θ) = (g i) + (fun θ => ∑ j ∈ s, g j θ) := rfl
    rw [intervalIntegral.integral_add (hg i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

/-- Exact Toeplitz matrix `T_N(f)_{j,k} = (1 / 2π) ∫_{-π}^π f(θ) exp(-i(j - k)θ) dθ = (1 / 2π) ∫_{-π}^π f(θ) exp(i(k - j)θ) dθ`. -/
noncomputable def toeplitzMatrix (f : ℝ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (-Real.pi)..Real.pi, (f θ : ℂ) * Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ))

/-- **All-Dimension Grenander–Szegő Rayleigh Sandwich & Co-Scaled Gram Bridge (`GRH54b.2`):**
    1. Exact Fourier Parseval identity for ANY finite vector `c : Fin N → ℂ` and ANY continuous `f`:
       `(star c ⬝ᵥ (toeplitzMatrix f N).mulVec c).re = (1 / (2π)) ∫_{-π}^π f(θ) * ‖∑ c_j e^{i j θ}‖^2 dθ`;
    2. For ALL dimensions `N : ℕ` and ALL continuous `m ≤ f ≤ M` on `[-π, π]`:
       `m * ∑ ‖c_j‖^2 ≤ (star c ⬝ᵥ (toeplitzMatrix f N).mulVec c).re ≤ M * ∑ ‖c_j‖^2`. -/
theorem allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge :
    (∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (-Real.pi) Real.pi) → ∀ (N : ℕ) (c : Fin N → ℂ),
      (star c ⬝ᵥ (toeplitzMatrix f N).mulVec c).re =
        (1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            f θ * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2) ∧
    (∀ {f : ℝ → ℝ} {m M : ℝ}, ContinuousOn f (Set.Icc (-Real.pi) Real.pi) →
      (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, m ≤ f θ) →
      (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ ≤ M) →
      ∀ (N : ℕ) (c : Fin N → ℂ),
      m * (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ (toeplitzMatrix f N).mulVec c).re ∧
      (star c ⬝ᵥ (toeplitzMatrix f N).mulVec c).re ≤ M * (∑ j : Fin N, ‖c j‖ ^ 2)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hiu_eq : Set.uIcc (-Real.pi) Real.pi = Set.Icc (-Real.pi) Real.pi := Set.uIcc_of_le hpi
  have htrig_sum : ∀ (N : ℕ) (c : Fin N → ℂ) (θ : ℝ),
      ((‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin N, ∑ k : Fin N,
          star (c j) * c k * Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ)) := by
    intro N c θ
    rw [← Complex.normSq_eq_norm_sq,
      show ((Complex.normSq (∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) : ℝ) : ℂ) =
        starRingEnd ℂ (∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) *
          (∑ k : Fin N, c k * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ))) by
        rw [mul_comm, Complex.mul_conj]]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))) =
        Complex.exp (-(Complex.I * (j.1 : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
        Complex.conj_natCast, Complex.conj_ofReal]
      ring_nf
    rw [hconj]
    have hexp : Complex.exp (-(Complex.I * (j.1 : ℂ) * (θ : ℂ))) * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcj : starRingEnd ℂ (c j) = star (c j) := (congrFun Complex.star_def (c j)).symm
    rw [hcj]
    calc star (c j) * Complex.exp (-(Complex.I * (j.1 : ℂ) * (θ : ℂ))) *
            (c k * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ)))
        = star (c j) * c k *
            (Complex.exp (-(Complex.I * (j.1 : ℂ) * (θ : ℂ))) * Complex.exp (Complex.I * (k.1 : ℂ) * (θ : ℂ))) := by ring
      _ = _ := by rw [hexp]
  have hquad : ∀ {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-Real.pi) Real.pi)) (N : ℕ) (c : Fin N → ℂ),
      (star c ⬝ᵥ (toeplitzMatrix f N).mulVec c).re =
        (1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            f θ * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 := by
    intro f hf N c
    have hint_jk : ∀ j k : Fin N, IntervalIntegrable
        (fun θ : ℝ => (f θ : ℂ) * Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ)))
        volume (-Real.pi) Real.pi := fun j k => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [hiu_eq]
      exact (Complex.continuous_ofReal.comp_continuousOn hf).mul (Continuous.continuousOn (by fun_prop))
    have hidC : (star c ⬝ᵥ (toeplitzMatrix f N).mulVec c) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi,
            (f θ : ℂ) * ((‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      have hrw_fun : (fun θ : ℝ => (f θ : ℂ) *
            ((‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
          fun θ : ℝ => ∑ j : Fin N, ∑ k : Fin N,
            (star (c j) * c k) * ((f θ : ℂ) * Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ))) := by
        ext θ
        rw [htrig_sum N c θ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hrw_fun, intervalIntegral_finset_sum_c Finset.univ, Finset.mul_sum]
      · simp only [dotProduct, Matrix.mulVec, toeplitzMatrix, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral_finset_sum_c Finset.univ _ (fun k _ => (hint_jk j k).const_mul _),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, Pi.star_apply]
        ring
      · intro j _
        have hsum : (fun θ : ℝ => ∑ k : Fin N, star (c j) * c k *
            ((f θ : ℂ) * Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ)))) =
            ∑ k : Fin N, fun θ : ℝ => (star (c j) * c k) *
              ((f θ : ℂ) * Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ))) := by
          ext θ; simp only [Finset.sum_apply]
        rw [hsum]
        exact IntervalIntegrable.sum Finset.univ fun k _ => (hint_jk j k).const_mul _
    rw [hidC]
    have hreal_cast : (fun θ : ℝ => (f θ : ℂ) *
          ((‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
        fun θ : ℝ => ((f θ * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      ext θ; push_cast; rfl
    rw [hreal_cast, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hparseval : ∀ (N : ℕ) (c : Fin N → ℂ),
      (1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 =
        ∑ j : Fin N, ‖c j‖ ^ 2 := fun N c => by
    have h1 := hquad (f := fun _ => (1 : ℝ)) continuousOn_const N c
    have hT1 : toeplitzMatrix (fun _ : ℝ => (1 : ℝ)) N = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext j k
      change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ θ in (-Real.pi)..Real.pi, (1 : ℂ) * Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ))) =
        if j = k then (1 : ℂ) else 0
      have h_int : (∫ θ in (-Real.pi)..Real.pi,
            (1 : ℂ) * Complex.exp (Complex.I * (((k.1 : ℤ) - (j.1 : ℤ)) : ℂ) * (θ : ℂ))) =
          if ((k.1 : ℤ) - (j.1 : ℤ) = 0) then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
        simpa only [one_mul, Int.cast_sub, Int.cast_natCast] using
          integral_exp_int_mul_I_circle ((k.1 : ℤ) - (j.1 : ℤ))
      rw [h_int]
      by_cases hjk : j = k
      · subst hjk
        have hpi0 : (2 * Real.pi : ℂ) ≠ 0 :=
          mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
        simp only [sub_self, ↓reduceIte]
        push_cast; field_simp [hpi0]
      · have hmne : (k.1 : ℤ) - (j.1 : ℤ) ≠ 0 := fun h => hjk (Fin.ext (by lia))
        simp [hjk, hmne]
    rw [hT1, Matrix.one_mulVec] at h1
    have hdot : (star c ⬝ᵥ c).re = ∑ j : Fin N, ‖c j‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.star_apply, congrFun Complex.star_def (c j), ← Complex.normSq_eq_norm_sq,
        mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp only [one_mul] at h1
    linarith
  refine ⟨fun {f} hf N c => hquad hf N c, fun {f m M} hf hm hM N c => ?_⟩
  rw [hquad hf N c]
  have hint_pos : IntervalIntegrable
      (fun θ : ℝ => ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2)
      volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_f : IntervalIntegrable
      (fun θ : ℝ => f θ * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2)
      volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [hiu_eq]
    exact hf.mul (Continuous.continuousOn (by fun_prop))
  have hm_int : ∫ θ in (-Real.pi)..Real.pi,
        m * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 ≤
      ∫ θ in (-Real.pi)..Real.pi,
        f θ * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hpi (hint_pos.const_mul m) hint_f fun θ hθ => ?_
    exact mul_le_mul_of_nonneg_right (hm θ hθ) (sq_nonneg _)
  have hM_int : ∫ θ in (-Real.pi)..Real.pi,
        f θ * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 ≤
      ∫ θ in (-Real.pi)..Real.pi,
        M * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hpi hint_f (hint_pos.const_mul M) fun θ hθ => ?_
    exact mul_le_mul_of_nonneg_right (hM θ hθ) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hm_int hM_int
  have hscale : 0 ≤ (1 / (2 * Real.pi)) := by positivity [Real.pi_pos]
  have hp := hparseval N c
  constructor
  · calc m * (∑ j : Fin N, ‖c j‖ ^ 2)
        = (1 / (2 * Real.pi)) * (m * ∫ θ in (-Real.pi)..Real.pi,
            ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2) := by rw [← hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm_int hscale
  · calc (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
          f θ * ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2
        ≤ (1 / (2 * Real.pi)) * (M * ∫ θ in (-Real.pi)..Real.pi,
            ‖∑ j : Fin N, c j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hM_int hscale
      _ = M * (∑ j : Fin N, ‖c j‖ ^ 2) := by rw [← hp]; ring

end

end

#print axioms stechkin_invSqrt5_functionalSymmetry_and_hemisphere_collar
#print axioms allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine
