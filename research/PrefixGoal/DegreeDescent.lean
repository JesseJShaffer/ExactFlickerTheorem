module

public import research.PrefixGoal.PrefixScaffold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal

open Polynomial
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open HigherDegJensenHyperbolicityBridge PolarDerivAndSzegoEngine
open MaloSchurInterlacingAndHigherTuranRow0Engine

@[expose] public section

/-- The binomial symbol keeps the row index fixed and lowers its degree. -/
theorem jensen_degree_filter (γ : ℕ → ℝ) {d D : ℕ} (h : d ≤ D) (n : ℕ) :
    szegoComp D ((X + 1 : ℝ[X]) ^ d) (jensenPoly γ D n) = jensenPoly γ d n := by
  ext k
  rw [szegoComp_coeff, coeff_X_add_one_pow, jensenPoly_coeff, jensenPoly_coeff]
  by_cases hk : k ≤ d
  · have hD := hk.trans h
    simp only [hk, hD, ite_true]
    have hn : (D.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hD).ne'
    field_simp [hn]
  · simp [hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Only the symbol has a root sign requirement for this application of Szegő composition. -/
theorem jensen_hyperbolic_of_larger_degree {γ : ℕ → ℝ} {d D n : ℕ}
    (h : d ≤ D) (hd : γ (n+d) ≠ 0) (hD : γ (n+D) ≠ 0)
    (parent : IsHyperbolicRealPoly (jensenPoly γ D n)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  have symbol : IsHyperbolicRealPoly ((X + 1 : ℝ[X]) ^ d) := by
    intro z hz
    simp only [map_pow, map_add, aeval_X, map_one] at hz
    have he := eq_zero_of_pow_eq_zero hz
    have him := congrArg Complex.im he
    simpa using him
  have nonpos : ∀ r : ℝ, (((X + 1 : ℝ[X]) ^ d).eval r) = 0 → r ≤ 0 := by
    intro r hr
    simp only [eval_pow, eval_add, eval_X, eval_one] at hr
    linarith [eq_zero_of_pow_eq_zero hr]
  have symbol_deg : ((X + 1 : ℝ[X]) ^ d).natDegree ≤ D := by
    simpa using h
  have nz := (jensenPoly_ne_zero_and_natDegree (γ := γ) (n := n) (d := d) hd).1
  have highdeg := (jensenPoly_ne_zero_and_natDegree (γ := γ) (n := n) (d := D) hD).2
  rw [← jensen_degree_filter γ h n] at nz ⊢
  exact szegoComp_hyperbolic_of_allNeg symbol parent symbol_deg highdeg.le nonpos nz

/-- A single high row-zero polynomial supplies the full lower triangle. -/
theorem Family.triangle_from_degree (f : Family) {d n D : ℕ} (h : d+n ≤ D)
    (parent : IsHyperbolicRealPoly (jensenPoly f.gamma D 0)) :
    IsHyperbolicRealPoly (jensenPoly f.gamma d n) := by
  apply shifted_of_diagonal d n (f.positive _).ne'
  exact jensen_hyperbolic_of_larger_degree h (f.positive _).ne' (f.positive _).ne' parent

/-- For the specified finite prefix, one degree suffices, including when the prefix is empty. -/
theorem Family.prefix_from_one_degree (f : Family) (d : ℕ) (hd : 5 ≤ d) {D : ℕ}
    (height : d + f.cutoff d (by lia) ≤ D+1)
    (parent : IsHyperbolicRealPoly (jensenPoly f.gamma D 0)) :
    ∀ n < f.cutoff d (by lia), IsHyperbolicRealPoly (jensenPoly f.gamma d n) := by
  intro n hn
  exact f.triangle_from_degree (by lia) parent

/-- Successes on any unbounded set of row-zero degrees force all degrees and all shifts. -/
theorem Family.all_iff_cofinal (f : Family) :
    AllJensenHyperbolicContract f.gamma ↔
    ∀ b : ℕ, ∃ D ≥ b, IsHyperbolicRealPoly (jensenPoly f.gamma D 0) := by
  constructor
  · intro all b
    exact ⟨b+1, by lia, all _ 0 (by lia)⟩
  · intro high d n _
    obtain ⟨D, h, hD⟩ := high (d+n)
    exact f.triangle_from_degree h hD

/-- With the existing tail theorem, the collection of all finite prefixes has
    the full strength of all Jensen rows, even when a chosen cutoff is zero. -/
theorem Family.all_iff_finite_prefixes (f : Family) :
    AllJensenHyperbolicContract f.gamma ↔
    ∀ d : ℕ, (hd : 5 ≤ d) → ∀ n < f.cutoff d (by lia),
      IsHyperbolicRealPoly (jensenPoly f.gamma d n) := by
  constructor
  · intro all d hd n _
    exact all d n (by lia)
  · intro prefixes
    apply f.all_iff_cofinal.mpr
    intro b
    exact ⟨b+5, by lia, f.from_prefix (b+5) (by lia) (prefixes _ (by lia)) 0⟩

/-- For a shifted zero a+ib lying above a verified height T, its square lies
    on the left and satisfies the squared sine bound for every d ≤ T². -/
theorem squared_zero_sector_bound {a b T : ℝ} {d : ℕ}
    (ha : |a| ≤ 1/2) (hT : 1/2 < T) (hb : T ≤ |b|) (hd : (d : ℝ) ≤ T^2) :
    a^2-b^2 < 0 ∧ (d : ℝ)*(2*a*b)^2 ≤ (a^2+b^2)^2 := by
  have ha2 : a^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hT0 : 0 ≤ T := by linarith
  have hb2 : T^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hT0 hb 2
  have hprod := mul_le_mul_of_nonneg_right (show (2*a)^2 ≤ 1 by nlinarith) (sq_nonneg b)
  have him : (2*a*b)^2 ≤ b^2 := by nlinarith only [hprod]
  constructor
  · nlinarith [sq_nonneg (T-1/2)]
  · calc
      (d : ℝ)*(2*a*b)^2 ≤ b^2*b^2 := mul_le_mul (hd.trans hb2) him (sq_nonneg _) (sq_nonneg _)
      _ ≤ (a^2+b^2)^2 := by nlinarith only [sq_nonneg (a^2), mul_nonneg (sq_nonneg a) (sq_nonneg b)]

end

#print axioms jensen_degree_filter
#print axioms jensen_hyperbolic_of_larger_degree
#print axioms Family.triangle_from_degree
#print axioms Family.prefix_from_one_degree
#print axioms Family.all_iff_cofinal
#print axioms Family.all_iff_finite_prefixes
#print axioms squared_zero_sector_bound
end ExactFlickerTheorem.Research.PrefixGoal
