module

public import RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
public import RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
public import RiemannHypothesis.Research.AdaptiveTonelliMellinPoleAndOrder4Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExBiquadraticTatuzawaAndModelBEulerEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open UniversalPageTheoremAndDeuringHeilbronnHemisphere
open DeuringHeilbronnRepulsionAndHemisphereWidening
open AdaptiveTonelliMellinPoleAndOrder4Bridge

@[expose] public section

/-!
# `GRH54a` — PrimeEX Biquadratic Tatuzawa Exclusion & Model-B Continuous-`r` Euler Parseval

1. **`primeEx_biquadratic_fiveProfile_nonneg_and_tatuzawa_twoConductor_bridge`:**
   - Proves across ALL pairs of real primitive characters `(χ₁ mod N₁, χ₂ mod N₂)` that the five
     non-zero local prime profiles `(0, ±1) × (0, ±1)` of `(1 + χ₁(n).re) * (1 + χ₂(n).re)` lie in
     `{0, 1, 2, 4} ⊆ ℝ_{≥ 0}` and preserve nonnegativity under PrimeEX squarefree `μ(n)^2` weighting;
   - Bridges directly to `UniversalPageTheoremAndDeuringHeilbronnHemisphere`'s `c_Page = 1 / 383`
     all-conductor uniqueness & window exclusion on `[2, Q]`.
2. **`modelB_continuous_euler_scaling_and_ramanujan_pq_parseval_bridge`:**
   - Clean-room continuous-`r` Model-B geometric Euler factor `HasSum (fun k => ((p : ℂ)^(-s))^k) (1 - (p : ℂ)^(-s))⁻¹`
     (`2 ≤ p`, `0 < s.re`), discrete hyperplane zero-sum Parseval identity, and exact `4 q r (q - r) ≤ q^3`
     parabolic tail bound.
-/

noncomputable section

/-- **PrimeEX Biquadratic Five-Profile Positivity & All-Conductor Tatuzawa Window Exclusion (`GRH54a.1`):**
    1. For ANY real characters `χ₁ mod N₁, χ₂ mod N₂` (`χ₁^2 = 1, χ₂^2 = 1`), EVERY integer `n` produces
       a local biquadratic value in `{0, 1, 2, 4}` (`≥ 0`), and remains nonnegative under `μ(n)^2` PrimeEX weight;
    2. Exact four-character nonnegativity of `1 + χ₁ + χ₂ + (χ₁·χ₂)` at every natural `n`;
    3. Universal Page/Tatuzawa conductor-window exclusion (`Q ≥ 2`, `1 / 383`): in `[2, Q]`, at most ONE
       real primitive character has a real zero in `[1 - (1 / 383) / log(Q^2), 1)`, hence any exception
       eliminates ALL other real primitive conductors up to `Q`. -/
theorem primeEx_biquadratic_fiveProfile_nonneg_and_tatuzawa_twoConductor_bridge :
    (∀ {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
      {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
      (_h1 : χ₁ ^ 2 = 1) (_h2 : χ₂ ^ 2 = 1) (n : ℕ),
      let w : ℝ := (1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re)
      (w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 4) ∧
      0 ≤ w ∧
      0 ≤ (ArithmeticFunction.moebius n : ℝ) ^ 2 * w ∧
      0 ≤ ((1 : ℂ) + χ₁ (n : ZMod N₁) + χ₂ (n : ZMod N₂) +
        (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂))).re) ∧
    (∀ {Q : ℕ}, 2 ≤ Q →
      ∃ N₀ : ℕ, ∃ _ : NeZero N₀, ∃ χ₀ : DirichletCharacter ℂ N₀,
        ∀ {N : ℕ} [NeZero N], 2 ≤ N → N ≤ Q →
          ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive → χ ^ 2 = 1 →
            (N = N₀ → ¬ HEq χ χ₀) →
            ∀ β : ℝ, 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β → β < 1 →
              DirichletCharacter.LFunction χ (β : ℂ) ≠ 0) := by
  refine ⟨fun {N₁ N₂} _ _ {χ₁ χ₂} h1 h2 n => ?_, fun {Q} hQ => ?_⟩
  · have htri : ∀ {M : ℕ} {χ : DirichletCharacter ℂ M}, χ ^ 2 = 1 → ∀ a : ZMod M,
        χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := fun {_} {χ} hχ2 a => by
      by_cases ha : IsUnit a
      · have hsq : (χ a) ^ 2 = 1 := by
          have hpow : (χ ^ 2) a = χ a ^ 2 := by rw [pow_two, MulChar.mul_apply, ← pow_two]
          rw [hχ2, MulChar.one_apply ha] at hpow
          exact hpow.symm
        have hfac : (χ a - 1) * (χ a + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with hz | hz
        · exact Or.inr (Or.inl (sub_eq_zero.mp hz))
        · exact Or.inr (Or.inr (by linear_combination hz))
      · exact Or.inl (χ.map_nonunit ha)
    have ht1 := htri h1 (n : ZMod N₁)
    have ht2 := htri h2 (n : ZMod N₂)
    have hval : (1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re) = 0 ∨
        (1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re) = 1 ∨
        (1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re) = 2 ∨
        (1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re) = 4 := by
      rcases ht1 with ha | ha | ha <;> rcases ht2 with hb | hb | hb <;>
        simp only [ha, hb, Complex.zero_re, Complex.one_re, Complex.neg_re] <;> norm_num
    have hnn : 0 ≤ (1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re) := by
      rcases hval with h | h | h | h <;> rw [h] <;> norm_num
    have hmu : 0 ≤ (ArithmeticFunction.moebius n : ℝ) ^ 2 *
        ((1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re)) :=
      mul_nonneg (sq_nonneg _) hnn
    exact ⟨hval, hnn, hmu, (four_char_product_re_eq_and_nonneg h1 h2 n).2⟩
  · obtain ⟨N₀, hNe, χ₀, hwin⟩ := page_window_at_most_one_exceptional_real_char hQ
    exact ⟨N₀, hNe, χ₀, fun {N} _ hN2 hNQ {χ} hp h2 hne β hlo hlt =>
      hwin N hN2 hNQ χ hp h2 hne β hlo hlt⟩

/-- **Model-B Continuous-`r` Geometric Euler Factor & Discrete Parseval Bridge (`GRH54a.2`):**
    1. For EVERY prime-like base `p ≥ 2` and complex `s` with `0 < s.re`, `‖p^{-s}‖ = p^{-s.re} < 1`
       and the Model-B geometric Euler series sums strictly to `(1 - p^{-s})⁻¹`;
    2. Universal zero-mean discrete hyperplane projection (`q f r - ∑ f`) satisfies exact integer
       Parseval identity `∑ (q f r - S)^2 = q^2 ∑ f^2 - q S^2` and parabolic tail `4 q r (q - r) ≤ q^3`. -/
theorem modelB_continuous_euler_scaling_and_ramanujan_pq_parseval_bridge :
    (∀ {p : ℕ}, 2 ≤ p → ∀ {s : ℂ}, 0 < s.re →
      ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) ∧
      ‖(p : ℂ) ^ (-s)‖ < 1 ∧
      HasSum (fun k : ℕ => ((p : ℂ) ^ (-s)) ^ k) (1 - (p : ℂ) ^ (-s))⁻¹) ∧
    (∀ {q : ℕ} (f : Fin q → ℤ),
      let S : ℤ := ∑ j : Fin q, f j
      (∑ r : Fin q, ((q : ℤ) * f r - S)) = 0 ∧
      (∑ r : Fin q, ((q : ℤ) * f r - S) ^ 2) =
        (q : ℤ) ^ 2 * (∑ r : Fin q, f r ^ 2) - (q : ℤ) * S ^ 2) ∧
    (∀ q r : ℕ, r ≤ q → 4 * q * r * (q - r) ≤ q ^ 3) := by
  refine ⟨fun {p} hp {s} hs => ?_, fun {q} f => ?_, fun q r hr => ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.cast_pos.mp hp_pos), Complex.neg_re]
    have hlt1 : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs)
    have hnorm_lt : ‖(p : ℂ) ^ (-s)‖ < 1 := by rwa [hnorm]
    have hsum := hasSum_geometric_of_norm_lt_one hnorm_lt
    exact ⟨hnorm, hnorm_lt, hsum⟩
  · intro S
    have hsum0 : (∑ r : Fin q, ((q : ℤ) * f r - S)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [S]; ring
    have hsq : (∑ r : Fin q, ((q : ℤ) * f r - S) ^ 2) =
        (q : ℤ) ^ 2 * (∑ r : Fin q, f r ^ 2) - (q : ℤ) * S ^ 2 := by
      have hterm : ∀ r : Fin q, ((q : ℤ) * f r - S) ^ 2 =
          (q : ℤ) ^ 2 * f r ^ 2 - 2 * (q : ℤ) * S * f r + S ^ 2 := fun r => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [S]; ring
    exact ⟨hsum0, hsq⟩
  · zify [hr]
    have hsq : 0 ≤ ((q : ℤ) - 2 * (r : ℤ)) ^ 2 := sq_nonneg _
    nlinarith

end

end

#print axioms primeEx_biquadratic_fiveProfile_nonneg_and_tatuzawa_twoConductor_bridge
#print axioms modelB_continuous_euler_scaling_and_ramanujan_pq_parseval_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExBiquadraticTatuzawaAndModelBEulerEngine
