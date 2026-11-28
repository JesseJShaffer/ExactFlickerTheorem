module

public import RiemannHypothesis.Research.EstermannTaylorAndHeckeEngine
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExBiquadraticProfileEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators ArithmeticFunction.Moebius LSeries.notation
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannTaylorAndHeckeEngine

@[expose] public section

/-!
# Biquadratic & PrimeEX (`#023`/`#024`) 5-Profile Arithmetic Coefficient Engine (`GRH57a` Module 2B-0)

Provides the multiplicative biquadratic Dirichlet coefficients `a₁₂` and PrimeEX-dehydrated
coefficients `a₁₂^{PX} := sqMoebiusAF * a₁₂` (`LSeries = ζ(2s)⁻¹ ζ(s) L(s, χ₁) L(s, χ₂) L(s, ψ)`):
1. `toAF`, `sqMoebiusAF`, and `LSeries_sqMoebiusAF` (`1/2 < Re(s)`).
2. `biquadratic_dirichlet_coeff_nonneg`: multiplicativity, `a₁₂ 1 = 1`, `0 ≤ a₁₂ n`, and `LSeries` identity.
3. `primeEx_biquadratic_five_profile_nonneg`: recurrence `a₁₂^{PX}(p^k) = a₁₂(p^k) - a₁₂(p^{k-2})`,
   verification across all 6 prime-power symmetry profiles (including `(-1,0)/(0,-1)` 100% annihilation),
   `0 ≤ a₁₂^{PX} n`, `(a₁₂^{PX} n).re ≤ (a₁₂ n).re`, and exact `LSeries` identity.
-/

-- ============================================================================
-- SECTION 1: ARITHMETIC FUNCTION HELPERS & `sqMoebiusAF`
-- ============================================================================

open scoped ComplexOrder in
private lemma real_cast_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simp [hx], by simp⟩

noncomputable def toAF {M : ℕ} (χ : DirichletCharacter ℂ M) : ArithmeticFunction ℂ :=
  toArithmeticFunction (χ ·)

lemma isMultiplicative_toAF {M : ℕ} (χ : DirichletCharacter ℂ M) :
    (toAF χ).IsMultiplicative :=
  DirichletCharacter.isMultiplicative_toArithmeticFunction χ

lemma toAF_prime_pow {M : ℕ} (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    toAF χ (p ^ k) = (χ (p : ZMod M)) ^ k := by
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [toAF, ← χ.apply_eq_toArithmeticFunction_apply hpk, Nat.cast_pow, map_pow]

lemma LSeriesSummable_toAF {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(toAF χ) s :=
  (LSeriesSummable_congr _ fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs

lemma LSeries_toAF {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(toAF χ) s = DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

instance instNeZeroNatLcm {a b : ℕ} [NeZero a] [NeZero b] : NeZero (Nat.lcm a b) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩

noncomputable def sqMoebiusAF : ArithmeticFunction ℂ where
  toFun n := if IsSquare n then (μ n.sqrt : ℂ) else 0
  map_zero' := by simp

lemma isMultiplicative_sqMoebiusAF : sqMoebiusAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sqMoebiusAF], fun {m n} hm hn hcop => ?_⟩
  by_cases hmn : IsSquare m ∧ IsSquare n
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hmn
    have hsq : IsSquare (a * a * (b * b)) := ⟨a * b, by ring⟩
    have hsqrt_m : (a * a).sqrt = a := Nat.sqrt_eq a
    have hsqrt_n : (b * b).sqrt = b := Nat.sqrt_eq b
    have hsqrt_mn : (a * a * (b * b)).sqrt = a * b := by
      rw [show a * a * (b * b) = (a * b) * (a * b) by ring, Nat.sqrt_eq]
    have hcop_ab : a.Coprime b :=
      hcop.of_dvd_left (dvd_mul_right a a) |>.of_dvd_right (dvd_mul_right b b)
    have hsqa : IsSquare (a * a) := ⟨a, rfl⟩
    have hsqb : IsSquare (b * b) := ⟨b, rfl⟩
    simp only [sqMoebiusAF, ArithmeticFunction.coe_mk, hsq, hsqa, hsqb, ↓reduceIte,
      hsqrt_mn, hsqrt_m, hsqrt_n]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab, Int.cast_mul]
  · have hnsq : ¬ IsSquare (m * n) := by
      intro hsq_mn
      apply hmn
      have hev := Nat.isSquare_iff_even_factorization.mp hsq_mn
      refine ⟨Nat.isSquare_iff_even_factorization.mpr fun p hp => ?_,
        Nat.isSquare_iff_even_factorization.mpr fun p hp => ?_⟩
      · have hfac := hev p hp
        rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply] at hfac
        by_cases hpn : p ∣ n
        · have hpm : ¬ p ∣ m := fun hpm => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
          rw [Nat.factorization_eq_zero_of_not_dvd hpm]; simp
        · rw [Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at hfac; exact hfac
      · have hfac := hev p hp
        rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply] at hfac
        by_cases hpm : p ∣ m
        · have hpn : ¬ p ∣ n := fun hpn => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
          rw [Nat.factorization_eq_zero_of_not_dvd hpn]; simp
        · rw [Nat.factorization_eq_zero_of_not_dvd hpm, zero_add] at hfac; exact hfac
    have h0 : ¬ IsSquare m ∨ ¬ IsSquare n := not_and_or.mp hmn
    simp only [sqMoebiusAF, ArithmeticFunction.coe_mk, hnsq, ↓reduceIte]
    rcases h0 with hm0 | hn0
    · simp [hm0]
    · simp [hn0]

private lemma sqMoebiusAF_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sqMoebiusAF (p ^ k) = if k = 0 then 1 else if k = 2 then -1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [sqMoebiusAF]
  rcases eq_or_ne k 2 with rfl | hk2
  · have hsq : IsSquare (p ^ 2) := ⟨p, sq p⟩
    have hsqrt : (p ^ 2).sqrt = p := by rw [sq, Nat.sqrt_eq]
    simp [sqMoebiusAF, hsq, hsqrt, ArithmeticFunction.moebius_apply_prime hp]
  · simp only [hk0, ↓reduceIte, hk2]
    by_cases hev : Even k
    · obtain ⟨m, rfl⟩ := hev
      have hm0 : m ≠ 0 := by intro h; subst h; exact hk0 rfl
      have hm1 : m ≠ 1 := by intro h; subst h; exact hk2 rfl
      have hsq : IsSquare (p ^ (m + m)) := ⟨p ^ m, by rw [pow_add]⟩
      have hsqrt : (p ^ (m + m)).sqrt = p ^ m := by rw [pow_add, Nat.sqrt_eq]
      simp [sqMoebiusAF, hsq, hsqrt, ArithmeticFunction.moebius_apply_prime_pow hp hm0, hm1]
    · have hnsq : ¬ IsSquare (p ^ k) := by
        intro hsq
        have hfac := Nat.isSquare_iff_even_factorization.mp hsq p hp
        rw [Nat.factorization_pow_self hp] at hfac
        exact hev hfac
      simp [sqMoebiusAF, hnsq]

private lemma sqMoebiusAF_mul_prime_pow (f : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) :
    (sqMoebiusAF * f) 1 = f 1 ∧
    (sqMoebiusAF * f) p = f p ∧
    ∀ m : ℕ, (sqMoebiusAF * f) (p ^ (m + 2)) = f (p ^ (m + 2)) - f (p ^ m) := by
  have hconv : ∀ k : ℕ, (sqMoebiusAF * f) (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), sqMoebiusAF (p ^ i) * f (p ^ (k - i)) := fun k => by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => sqMoebiusAF x * f y),
      Nat.sum_divisors_prime_pow hp]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos]
  refine ⟨by simp [isMultiplicative_sqMoebiusAF.1], ?_, fun m => ?_⟩
  · have h1 := hconv 1
    rw [pow_one] at h1
    rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
    rw [sqMoebiusAF_prime_pow hp 0, sqMoebiusAF_prime_pow hp 1]
    norm_num
  · rw [hconv (m + 2), Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range m, sqMoebiusAF (p ^ (x + 1 + 1 + 1)) *
        f (p ^ (m + 2 - (x + 1 + 1 + 1))) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [sqMoebiusAF_prime_pow hp (x + 1 + 1 + 1)]
        have hne2 : x + 1 + 1 + 1 ≠ 2 := by intro h; simp_all
        simp [hne2]
    rw [hrest, zero_add]
    have h0 := sqMoebiusAF_prime_pow hp 0
    have h1 := sqMoebiusAF_prime_pow hp 1
    have h2 := sqMoebiusAF_prime_pow hp 2
    simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero] at h0 h1 h2
    simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 by rfl]
    rw [h0, h1, h2, Nat.add_sub_cancel m 2]
    simp only [Nat.sub_zero, pow_add]
    norm_num
    ring

private lemma LSeries_sqMoebiusAF {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    LSeriesSummable ↗sqMoebiusAF s ∧ LSeries ↗sqMoebiusAF s = (riemannZeta (2 * s))⁻¹ := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hmu_sum : LSeriesSummable (fun k => (μ k : ℂ)) (2 * s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs2
  have hinj : Function.Injective (fun d : ℕ => d ^ 2) := fun d₁ d₂ h => by nlinarith
  have hterm_sq : ∀ d : ℕ, LSeries.term ↗sqMoebiusAF s (d ^ 2) =
      LSeries.term (fun k => (μ k : ℂ)) (2 * s) d := fun d => by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [LSeries.term]
    · have hd20 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd0
      have hsq : IsSquare (d ^ 2) := ⟨d, sq d⟩
      have hsqrt : (d ^ 2).sqrt = d := by rw [sq, Nat.sqrt_eq]
      simp only [LSeries.term, hd0, hd20, ↓reduceIte, sqMoebiusAF, ArithmeticFunction.coe_mk, hsq, hsqrt]
      have hnat : ((d ^ 2 : ℕ) : ℂ) = (((d : ℝ) : ℂ) * (d : ℂ)) := by push_cast; ring
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      rw [hnat, Complex.ofReal_mul_cpow (Nat.cast_nonneg d) (d : ℂ) s, Complex.ofReal_natCast,
        ← Complex.cpow_add _ _ hdC, show s + s = 2 * s by ring]
  have hzero_nonsq : ∀ n : ℕ, n ∉ Set.range (fun d : ℕ => d ^ 2) →
      LSeries.term ↗sqMoebiusAF s n = 0 := fun n hn => by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · have hnsq : ¬ IsSquare n := by
        rintro ⟨d, hsq⟩; exact hn ⟨d, by dsimp only; rw [sq, hsq]⟩
      simp [LSeries.term, hn0, sqMoebiusAF, hnsq]
  have hsq_sum : LSeriesSummable ↗sqMoebiusAF s :=
    (Function.Injective.summable_iff hinj hzero_nonsq).mp (hmu_sum.congr fun d => (hterm_sq d).symm)
  have hts : LSeries ↗sqMoebiusAF s = LSeries (fun k => (μ k : ℂ)) (2 * s) := by
    unfold LSeries
    have hsupp : Function.support (LSeries.term ↗sqMoebiusAF s) ⊆ Set.range (fun d : ℕ => d ^ 2) :=
      fun n hn => by_contra fun hnr => hn (hzero_nonsq n hnr)
    rw [← Function.Injective.tsum_eq hinj hsupp]
    exact tsum_congr hterm_sq
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs2
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs2] at hmul
  exact ⟨hsq_sum, hts ▸ eq_inv_of_mul_eq_one_right hmul⟩

-- ============================================================================
-- SECTION 2: BIQUADRATIC `a₁₂` & PRIMEEX `a₁₂^{PX}` 5-PROFILE NONNEGATIVITY
-- ============================================================================

private lemma mul_apply_natCast_eq {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) (n : ℕ) :
    (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm q₁ q₂)) =
      χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂) := by
  by_cases hu : IsUnit (n : ZMod (Nat.lcm q₁ q₂))
  · exact (mul_apply_natCast_split χ₁ χ₂ n).1 hu
  · obtain ⟨h0, h12⟩ := (mul_apply_natCast_split χ₁ χ₂ n).2 hu
    rw [h0]
    rcases h12 with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma real_char_trichotomy {M : ℕ} {χ : DirichletCharacter ℂ M}
    (hχ2 : χ ^ 2 = 1) (a : ZMod M) : χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases ha : IsUnit a
  · have hsq : (χ a) ^ 2 = 1 := by
      have h1 : (χ ^ 2) a = χ a ^ 2 := by rw [pow_two, MulChar.mul_apply, ← pow_two]
      rw [hχ2, MulChar.one_apply ha] at h1; exact h1.symm
    have hfac : (χ a - 1) * (χ a + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (by linear_combination h1))
  · exact Or.inl (χ.map_nonunit ha)

private lemma mul_toAF_prime_pow_succ (f : ArithmeticFunction ℂ) {M : ℕ}
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * toAF χ) (p ^ (k + 1)) =
      f (p ^ (k + 1)) + χ (p : ZMod M) * (f * toAF χ) (p ^ k) := by
  have hconv : ∀ m : ℕ, (f * toAF χ) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), f (p ^ i) * (χ (p : ZMod M)) ^ (m - i) := fun m => by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * toAF χ y),
      Nat.sum_divisors_prime_pow hp]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos, toAF_prime_pow χ hp]
  rw [hconv (k + 1), hconv k, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  have hsum_eq : ∑ i ∈ Finset.range (k + 1), f (p ^ i) * (χ (p : ZMod M)) ^ (k + 1 - i) =
      ∑ i ∈ Finset.range (k + 1), χ (p : ZMod M) * (f (p ^ i) * (χ (p : ZMod M)) ^ (k - i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + 1 - i = (k - i) + 1 by exact Nat.sub_add_comm hik, pow_succ]
    ring
  rw [hsum_eq, add_comm]

private lemma biquadratic_prime_pow_closed_forms
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    {p : ℕ} (hp : p.Prime) :
    let ψ := DirichletCharacter.mul χ₁ χ₂
    let a₁₂ : ArithmeticFunction ℂ := χ₁.zetaMul * toAF χ₂ * toAF ψ
    let c₁ := χ₁ (p : ZMod q₁)
    let c₂ := χ₂ (p : ZMod q₂)
    (∀ k : ℕ,
      (c₁ = 1 ∧ c₂ = 1 → a₁₂ (p ^ k) = ((k : ℂ) + 1) * ((k : ℂ) + 2) * ((k : ℂ) + 3) / 6) ∧
      ((c₁ = 1 ∧ c₂ = -1) ∨ (c₁ = -1 ∧ c₂ = 1) ∨ (c₁ = -1 ∧ c₂ = -1) →
        a₁₂ (p ^ k) = if Even k then ((k : ℂ) + 2) / 2 else 0) ∧
      ((c₁ = 1 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₂ = 1) → a₁₂ (p ^ k) = (k : ℂ) + 1) ∧
      ((c₁ = -1 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₂ = -1) →
        a₁₂ (p ^ k) = if Even k then 1 else 0) ∧
      (c₁ = 0 ∧ c₂ = 0 → a₁₂ (p ^ k) = 1)) := by
  intro ψ a₁₂ c₁ c₂
  set f₁ : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  set f₂ : ArithmeticFunction ℂ := χ₁.zetaMul
  set f₃ : ArithmeticFunction ℂ := f₂ * toAF χ₂
  have hf₂_eq : f₂ = f₁ * toAF χ₁ := rfl
  have hf₃_eq : f₃ = f₂ * toAF χ₂ := rfl
  have ha_eq : a₁₂ = f₃ * toAF ψ := rfl
  have hψp : ψ (p : ZMod (Nat.lcm q₁ q₂)) = c₁ * c₂ := mul_apply_natCast_eq χ₁ χ₂ p
  have hf₁_val : ∀ k : ℕ, f₁ (p ^ k) = 1 := fun k => by
    simp [f₁, ArithmeticFunction.zeta_apply, hp.ne_zero]
  have hf₂_succ : ∀ k : ℕ, f₂ (p ^ (k + 1)) = 1 + c₁ * f₂ (p ^ k) := fun k => by
    rw [hf₂_eq, mul_toAF_prime_pow_succ f₁ χ₁ hp k, hf₁_val]
  have hf₃_succ : ∀ k : ℕ, f₃ (p ^ (k + 1)) = f₂ (p ^ (k + 1)) + c₂ * f₃ (p ^ k) := fun k => by
    rw [hf₃_eq, mul_toAF_prime_pow_succ f₂ χ₂ hp k]
  have ha_succ : ∀ k : ℕ, a₁₂ (p ^ (k + 1)) = f₃ (p ^ (k + 1)) + (c₁ * c₂) * a₁₂ (p ^ k) := fun k => by
    rw [ha_eq, mul_toAF_prime_pow_succ f₃ ψ hp k, hψp]
  have hf₂_0 : f₂ 1 = 1 := χ₁.isMultiplicative_zetaMul.1
  have hf₃_0 : f₃ 1 = 1 := (χ₁.isMultiplicative_zetaMul.mul (isMultiplicative_toAF χ₂)).1
  have ha_0 : a₁₂ 1 = 1 :=
    ((χ₁.isMultiplicative_zetaMul.mul (isMultiplicative_toAF χ₂)).mul (isMultiplicative_toAF ψ)).1
  have h11 : c₁ = 1 ∧ c₂ = 1 → ∀ k : ℕ,
      f₂ (p ^ k) = (k : ℂ) + 1 ∧
      f₃ (p ^ k) = ((k : ℂ) + 1) * ((k : ℂ) + 2) / 2 ∧
      a₁₂ (p ^ k) = ((k : ℂ) + 1) * ((k : ℂ) + 2) * ((k : ℂ) + 3) / 6 := by
    rintro ⟨hc1, hc2⟩ k
    induction k with
    | zero => simp [hf₂_0, hf₃_0, ha_0]; norm_num
    | succ k ih =>
      have h2 := hf₂_succ k; rw [hc1, ih.1, one_mul] at h2
      have h3 := hf₃_succ k; rw [hc2, h2, ih.2.1, one_mul] at h3
      have h4 := ha_succ k; rw [hc1, hc2, mul_one, one_mul, h3, ih.2.2] at h4
      refine ⟨?_, ?_, ?_⟩
      · push_cast; linear_combination h2
      · push_cast; linear_combination h3
      · push_cast; linear_combination h4
  have h_pos_one : ∀ {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
      (η₁ : DirichletCharacter ℂ M₁) (η₂ : DirichletCharacter ℂ M₂),
      η₁ (p : ZMod M₁) = 1 → η₂ (p : ZMod M₂) = -1 → ∀ k : ℕ,
      (η₁.zetaMul * toAF η₂) (p ^ k) =
        if Even k then ((k : ℂ) + 2) / 2 else ((k : ℂ) + 1) / 2 := by
    intro M₁ M₂ _ _ η₁ η₂ hη1 hη2 k
    have hη2_0 : η₁.zetaMul 1 = 1 := η₁.isMultiplicative_zetaMul.1
    have hη3_0 : (η₁.zetaMul * toAF η₂) 1 = 1 :=
      (η₁.isMultiplicative_zetaMul.mul (isMultiplicative_toAF η₂)).1
    have hη2_k : ∀ m : ℕ, η₁.zetaMul (p ^ m) = (m : ℂ) + 1 := fun m => by
      induction m with
      | zero => simp [hη2_0]
      | succ m ih =>
        have hstep : η₁.zetaMul (p ^ (m + 1)) = f₁ (p ^ (m + 1)) + η₁ (p : ZMod M₁) * η₁.zetaMul (p ^ m) :=
          mul_toAF_prime_pow_succ f₁ η₁ hp m
        rw [hf₁_val, hη1, ih] at hstep; push_cast; linear_combination hstep
    induction k with
    | zero => simp [hη3_0]
    | succ k ih =>
      have hstep := mul_toAF_prime_pow_succ η₁.zetaMul η₂ hp k
      rw [hη2_k (k + 1), hη2, ih] at hstep
      rw [hstep]
      simp only [Nat.even_add_one]
      by_cases hk : Even k
      · simp [hk]; ring
      · simp [hk]; ring
  have h1m1 : c₁ = 1 ∧ c₂ = -1 → ∀ k : ℕ, a₁₂ (p ^ k) = if Even k then ((k : ℂ) + 2) / 2 else 0 := by
    rintro ⟨hc1, hc2⟩ k
    have hf3_k := h_pos_one χ₁ χ₂ hc1 hc2
    induction k with
    | zero => simp [ha_0]
    | succ k ih =>
      have h4 := ha_succ k
      rw [hc1, hc2, one_mul, hf3_k (k + 1), ih] at h4
      rw [h4]
      simp only [Nat.even_add_one]
      by_cases hk : Even k
      · simp [hk]; ring
      · simp [hk]
  have hm11 : c₁ = -1 ∧ c₂ = 1 → ∀ k : ℕ, a₁₂ (p ^ k) = if Even k then ((k : ℂ) + 2) / 2 else 0 := by
    rintro ⟨hc1, hc2⟩ k
    have h_comm : a₁₂ = (χ₂.zetaMul * toAF χ₁) * toAF ψ := by
      dsimp only [a₁₂, DirichletCharacter.zetaMul, toAF]
      ac_rfl
    have hf3_k := h_pos_one χ₂ χ₁ hc2 hc1
    induction k with
    | zero => simp [ha_0]
    | succ k ih =>
      have h4 : a₁₂ (p ^ (k + 1)) = (χ₂.zetaMul * toAF χ₁) (p ^ (k + 1)) +
          (c₁ * c₂) * a₁₂ (p ^ k) := by
        rw [h_comm, mul_toAF_prime_pow_succ (χ₂.zetaMul * toAF χ₁) ψ hp k, hψp]
      rw [hc1, hc2, neg_one_mul, hf3_k (k + 1), ih] at h4
      rw [h4]
      simp only [Nat.even_add_one]
      by_cases hk : Even k
      · simp [hk]; ring
      · simp [hk]
  have hm1m1 : c₁ = -1 ∧ c₂ = -1 → ∀ k : ℕ, a₁₂ (p ^ k) = if Even k then ((k : ℂ) + 2) / 2 else 0 := by
    rintro ⟨hc1, hc2⟩ k
    have h_comm : a₁₂ = (f₁ * toAF χ₁ * toAF ψ) * toAF χ₂ := by
      dsimp only [a₁₂, DirichletCharacter.zetaMul, f₁, toAF]
      ac_rfl
    have hf₂'_k : ∀ m : ℕ, (f₁ * toAF χ₁ * toAF ψ) (p ^ m) =
        if Even m then ((m : ℂ) + 2) / 2 else ((m : ℂ) + 1) / 2 := by
      intro m
      have hη2_0 : (f₁ * toAF χ₁) 1 = 1 := χ₁.isMultiplicative_zetaMul.1
      have hη3_0 : (f₁ * toAF χ₁ * toAF ψ) 1 = 1 :=
        (χ₁.isMultiplicative_zetaMul.mul (isMultiplicative_toAF ψ)).1
      have hc1' : χ₁ (p : ZMod q₁) = -1 := hc1
      have hη2_k : ∀ r : ℕ, (f₁ * toAF χ₁) (p ^ r) = if Even r then 1 else 0 := fun r => by
        induction r with
        | zero => simp [hη2_0]
        | succ r ihr =>
          have hs := mul_toAF_prime_pow_succ f₁ χ₁ hp r
          rw [hf₁_val, hc1', ihr] at hs
          rw [hs]
          simp only [Nat.even_add_one]
          by_cases hr : Even r <;> simp [hr]
      have hψ1 : ψ (p : ZMod (Nat.lcm q₁ q₂)) = 1 := by rw [hψp, hc1, hc2]; ring
      induction m with
      | zero => simp [hη3_0]
      | succ m ihm =>
        have hs := mul_toAF_prime_pow_succ (f₁ * toAF χ₁) ψ hp m
        rw [hψ1, one_mul, hη2_k (m + 1), ihm] at hs
        rw [hs]
        simp only [Nat.even_add_one]
        by_cases hm : Even m
        · simp [hm]; ring
        · simp [hm]; ring
    induction k with
    | zero => simp [ha_0]
    | succ k ih =>
      have h4 : a₁₂ (p ^ (k + 1)) = (f₁ * toAF χ₁ * toAF ψ) (p ^ (k + 1)) +
          c₂ * a₁₂ (p ^ k) := by
        rw [h_comm, mul_toAF_prime_pow_succ (f₁ * toAF χ₁ * toAF ψ) χ₂ hp k]
      rw [hc2, hf₂'_k (k + 1), ih] at h4
      rw [h4]
      simp only [Nat.even_add_one]
      by_cases hk : Even k
      · simp [hk]; ring
      · simp [hk]
  have h10 : (c₁ = 1 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₂ = 1) → ∀ k : ℕ, a₁₂ (p ^ k) = (k : ℂ) + 1 := by
    intro h k
    rcases h with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · induction k with
      | zero => simp [ha_0]
      | succ k _ =>
        have h3 := hf₃_succ k; rw [hc2, zero_mul, add_zero] at h3
        have h4 := ha_succ k; rw [hc2, mul_zero, zero_mul, add_zero, h3] at h4
        have hf2_val : ∀ m : ℕ, f₂ (p ^ m) = (m : ℂ) + 1 := fun m => by
          induction m with
          | zero => simp [hf₂_0]
          | succ m ihm =>
            have hs := hf₂_succ m; rw [hc1, one_mul, ihm] at hs
            rw [hs]; push_cast; ring
        rw [h4, hf2_val (k + 1)]
    · induction k with
      | zero => simp [ha_0]
      | succ k _ =>
        have hf2_val : ∀ m : ℕ, f₂ (p ^ m) = 1 := fun m => by
          induction m with
          | zero => simp [hf₂_0]
          | succ m _ => have hs := hf₂_succ m; rw [hc1, zero_mul, add_zero] at hs; exact hs
        have hf3_val : ∀ m : ℕ, f₃ (p ^ m) = (m : ℂ) + 1 := fun m => by
          induction m with
          | zero => simp [hf₃_0]
          | succ m ihm =>
            have hs := hf₃_succ m; rw [hf2_val (m + 1), hc2, one_mul, ihm] at hs
            rw [hs]; push_cast; ring
        have h4 := ha_succ k; rw [hc1, zero_mul, zero_mul, add_zero, hf3_val (k + 1)] at h4
        exact h4
  have hm10 : (c₁ = -1 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₂ = -1) →
      ∀ k : ℕ, a₁₂ (p ^ k) = if Even k then 1 else 0 := by
    intro h k
    rcases h with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · have hf2_val : ∀ m : ℕ, f₂ (p ^ m) = if Even m then 1 else 0 := fun m => by
        induction m with
        | zero => simp [hf₂_0]
        | succ m ihm =>
          have hs := hf₂_succ m; rw [hc1, ihm] at hs
          rw [hs]
          simp only [Nat.even_add_one]
          by_cases hm : Even m <;> simp [hm]
      induction k with
      | zero => simp [ha_0]
      | succ k _ =>
        have h3 := hf₃_succ k; rw [hc2, zero_mul, add_zero] at h3
        have h4 := ha_succ k; rw [hc2, mul_zero, zero_mul, add_zero, h3, hf2_val (k + 1)] at h4
        exact h4
    · have hf2_val : ∀ m : ℕ, f₂ (p ^ m) = 1 := fun m => by
        induction m with
        | zero => simp [hf₂_0]
        | succ m _ => have hs := hf₂_succ m; rw [hc1, zero_mul, add_zero] at hs; exact hs
      have hf3_val : ∀ m : ℕ, f₃ (p ^ m) = if Even m then 1 else 0 := fun m => by
        induction m with
        | zero => simp [hf₃_0]
        | succ m ihm =>
          have hs := hf₃_succ m; rw [hf2_val (m + 1), hc2, ihm] at hs
          rw [hs]
          simp only [Nat.even_add_one]
          by_cases hm : Even m <;> simp [hm]
      induction k with
      | zero => simp [ha_0]
      | succ k _ =>
        have h4 := ha_succ k; rw [hc1, zero_mul, zero_mul, add_zero, hf3_val (k + 1)] at h4
        exact h4
  have h00 : c₁ = 0 ∧ c₂ = 0 → ∀ k : ℕ, a₁₂ (p ^ k) = 1 := by
    rintro ⟨hc1, hc2⟩ k
    induction k with
    | zero => simp [ha_0]
    | succ k _ =>
      have hf2_val : ∀ m : ℕ, f₂ (p ^ m) = 1 := fun m => by
        induction m with
        | zero => simp [hf₂_0]
        | succ m _ => have hs := hf₂_succ m; rw [hc1, zero_mul, add_zero] at hs; exact hs
      have h3 := hf₃_succ k; rw [hc2, zero_mul, add_zero, hf2_val (k + 1)] at h3
      have h4 := ha_succ k; rw [hc1, zero_mul, zero_mul, add_zero, h3] at h4
      exact h4
  intro k
  exact ⟨fun h => (h11 h k).2.2, fun h => by rcases h with h | h | h; exacts [h1m1 h k, hm11 h k, hm1m1 h k],
    fun h => h10 h k, fun h => hm10 h k, fun h => h00 h k⟩

open scoped ComplexOrder in
public theorem biquadratic_dirichlet_coeff_nonneg
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁2 : χ₁ ^ 2 = 1) (hχ₂2 : χ₂ ^ 2 = 1) :
    let ψ := DirichletCharacter.mul χ₁ χ₂
    let a₁₂ : ArithmeticFunction ℂ := χ₁.zetaMul * toAF χ₂ * toAF ψ
    a₁₂.IsMultiplicative ∧
    a₁₂ 1 = 1 ∧
    (∀ n : ℕ, 0 ≤ a₁₂ n) ∧
    LSeries.abscissaOfAbsConv ↗a₁₂ ≤ 1 ∧
    (∀ {s : ℂ}, 1 < s.re →
      LSeriesSummable ↗a₁₂ s ∧
      LSeries ↗a₁₂ s = riemannZeta s * DirichletCharacter.LFunction χ₁ s *
        DirichletCharacter.LFunction χ₂ s * DirichletCharacter.LFunction ψ s) := by
  intro ψ a₁₂
  have hmult : a₁₂.IsMultiplicative :=
    (χ₁.isMultiplicative_zetaMul.mul (isMultiplicative_toAF χ₂)).mul (isMultiplicative_toAF ψ)
  have ha1 : a₁₂ 1 = 1 := hmult.1
  have hpp_nn : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, 0 ≤ a₁₂ (p ^ k) := fun {p} hp k => by
    have hcf := biquadratic_prime_pow_closed_forms (χ₁ := χ₁) (χ₂ := χ₂) hp k
    rcases real_char_trichotomy hχ₁2 (p : ZMod q₁) with hc1 | hc1 | hc1 <;>
      rcases real_char_trichotomy hχ₂2 (p : ZMod q₂) with hc2 | hc2 | hc2
    · rw [hcf.2.2.2.2 ⟨hc1, hc2⟩]; exact zero_le_one
    · rw [hcf.2.2.1 (Or.inr ⟨hc1, hc2⟩)]
      rw [show ((k : ℂ) + 1) = ((((k : ℝ) + 1 : ℝ) : ℂ)) by push_cast; ring]
      exact real_cast_nonneg (by positivity)
    · rw [hcf.2.2.2.1 (Or.inr ⟨hc1, hc2⟩)]
      split_ifs <;> [exact zero_le_one; exact le_rfl]
    · rw [hcf.2.2.1 (Or.inl ⟨hc1, hc2⟩)]
      rw [show ((k : ℂ) + 1) = ((((k : ℝ) + 1 : ℝ) : ℂ)) by push_cast; ring]
      exact real_cast_nonneg (by positivity)
    · rw [hcf.1 ⟨hc1, hc2⟩]
      rw [show (((k : ℂ) + 1) * ((k : ℂ) + 2) * ((k : ℂ) + 3) / 6) =
          ((((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 6 : ℝ)) : ℂ)) by push_cast; ring]
      exact real_cast_nonneg (by positivity)
    · rw [hcf.2.1 (Or.inl ⟨hc1, hc2⟩)]
      split_ifs
      · rw [show (((k : ℂ) + 2) / 2) = ((((((k : ℝ) + 2) / 2 : ℝ)) : ℂ)) by push_cast; ring]
        exact real_cast_nonneg (by positivity)
      · exact le_rfl
    · rw [hcf.2.2.2.1 (Or.inl ⟨hc1, hc2⟩)]
      split_ifs <;> [exact zero_le_one; exact le_rfl]
    · rw [hcf.2.1 (Or.inr (Or.inl ⟨hc1, hc2⟩))]
      split_ifs
      · rw [show (((k : ℂ) + 2) / 2) = ((((((k : ℝ) + 2) / 2 : ℝ)) : ℂ)) by push_cast; ring]
        exact real_cast_nonneg (by positivity)
      · exact le_rfl
    · rw [hcf.2.1 (Or.inr (Or.inr ⟨hc1, hc2⟩))]
      split_ifs
      · rw [show (((k : ℂ) + 2) / 2) = ((((((k : ℝ) + 2) / 2 : ℝ)) : ℂ)) by push_cast; ring]
        exact real_cast_nonneg (by positivity)
      · exact le_rfl
  have hann : ∀ n : ℕ, 0 ≤ a₁₂ n := fun n => by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [ArithmeticFunction.map_zero, le_refl]
    · rw [hmult.multiplicative_factorization _ hn0]
      exact Finset.prod_nonneg fun p hp => hpp_nn (Nat.prime_of_mem_primeFactors hp) _
  have hL : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable ↗a₁₂ s ∧
      LSeries ↗a₁₂ s = riemannZeta s * DirichletCharacter.LFunction χ₁ s *
        DirichletCharacter.LFunction χ₂ s * DirichletCharacter.LFunction ψ s := by
    intro s hs
    have hsz := χ₁.LSeriesSummable_zetaMul hs
    have hs2 := LSeriesSummable_toAF χ₂ hs
    have hsψ := LSeriesSummable_toAF ψ hs
    have hsum : LSeriesSummable ↗a₁₂ s :=
      ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hsz hs2) hsψ
    have hL_zmul : LSeries (χ₁.zetaMul ·) s = riemannZeta s * DirichletCharacter.LFunction χ₁ s := by
      symm
      rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
      · simp only [DirichletCharacter.LFunction_eq_LSeries χ₁ hs]
        congr 1
        · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
            ← ArithmeticFunction.natCoe_apply]
        · exact LSeries_congr χ₁.apply_eq_toArithmeticFunction_apply _
      · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
      · exact (LSeriesSummable_congr _ fun h => (χ₁.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
          DirichletCharacter.LSeriesSummable_of_one_lt_re χ₁ hs
    have hL_12 : LSeries ((χ₁.zetaMul * toAF χ₂) ·) s =
        LSeries (χ₁.zetaMul ·) s * LSeries ((toAF χ₂) ·) s := by
      rw [← ArithmeticFunction.coe_mul, LSeries_convolution' hsz hs2]
    have hL_eq : LSeries (a₁₂ ·) s = riemannZeta s * DirichletCharacter.LFunction χ₁ s *
        DirichletCharacter.LFunction χ₂ s * DirichletCharacter.LFunction ψ s := by
      dsimp only [a₁₂]
      rw [← ArithmeticFunction.coe_mul,
        LSeries_convolution' (ArithmeticFunction.LSeriesSummable_mul hsz hs2) hsψ,
        hL_12, hL_zmul, LSeries_toAF χ₂ hs, LSeries_toAF ψ hs]
    exact ⟨hsum, hL_eq⟩
  have habs : LSeries.abscissaOfAbsConv ↗a₁₂ ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hs => (hL hs).1
  exact ⟨hmult, ha1, hann, habs, hL⟩

open scoped ComplexOrder in
public theorem primeEx_biquadratic_five_profile_nonneg
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁2 : χ₁ ^ 2 = 1) (hχ₂2 : χ₂ ^ 2 = 1) :
    let ψ := DirichletCharacter.mul χ₁ χ₂
    let a₁₂ : ArithmeticFunction ℂ := χ₁.zetaMul * toAF χ₂ * toAF ψ
    let a₁₂_PX : ArithmeticFunction ℂ := sqMoebiusAF * a₁₂
    a₁₂_PX.IsMultiplicative ∧
    a₁₂_PX 1 = 1 ∧
    (∀ {p : ℕ}, p.Prime → ∀ k : ℕ, 2 ≤ k → a₁₂_PX (p ^ k) = a₁₂ (p ^ k) - a₁₂ (p ^ (k - 2))) ∧
    (∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
      (χ₁ (p : ZMod q₁) = 1 ∧ χ₂ (p : ZMod q₂) = 1 → a₁₂_PX (p ^ k) = ((k : ℂ) + 1) ^ 2) ∧
      (((χ₁ (p : ZMod q₁) = 1 ∧ χ₂ (p : ZMod q₂) = -1) ∨
        (χ₁ (p : ZMod q₁) = -1 ∧ χ₂ (p : ZMod q₂) = 1) ∨
        (χ₁ (p : ZMod q₁) = -1 ∧ χ₂ (p : ZMod q₂) = -1)) →
        a₁₂_PX (p ^ k) = if Even k then 1 else 0) ∧
      ((χ₁ (p : ZMod q₁) = 1 ∧ χ₂ (p : ZMod q₂) = 0) ∨
        (χ₁ (p : ZMod q₁) = 0 ∧ χ₂ (p : ZMod q₂) = 1) →
        a₁₂_PX (p ^ k) = if k = 0 then 1 else 2) ∧
      ((χ₁ (p : ZMod q₁) = -1 ∧ χ₂ (p : ZMod q₂) = 0) ∨
        (χ₁ (p : ZMod q₁) = 0 ∧ χ₂ (p : ZMod q₂) = -1) →
        (1 ≤ k → a₁₂_PX (p ^ k) = 0) ∧ a₁₂_PX (p ^ k) = if k = 0 then 1 else 0) ∧
      (χ₁ (p : ZMod q₁) = 0 ∧ χ₂ (p : ZMod q₂) = 0 →
        a₁₂_PX (p ^ k) = if k ≤ 1 then 1 else 0)) ∧
    (∀ n : ℕ, 0 ≤ a₁₂_PX n ∧ (a₁₂_PX n).re ≤ (a₁₂ n).re) ∧
    LSeries.abscissaOfAbsConv ↗a₁₂_PX ≤ 1 ∧
    (∀ {s : ℂ}, 1 < s.re →
      LSeriesSummable ↗a₁₂_PX s ∧
      LSeries ↗a₁₂_PX s = (riemannZeta (2 * s))⁻¹ *
        (riemannZeta s * DirichletCharacter.LFunction χ₁ s *
          DirichletCharacter.LFunction χ₂ s * DirichletCharacter.LFunction ψ s)) := by
  intro ψ a₁₂ a₁₂_PX
  obtain ⟨hmult12, ha12_1, ha12_nn, _, hL12⟩ := biquadratic_dirichlet_coeff_nonneg hχ₁2 hχ₂2
  have hmult_px : a₁₂_PX.IsMultiplicative := isMultiplicative_sqMoebiusAF.mul hmult12
  have ha_px_1 : a₁₂_PX 1 = 1 := hmult_px.1
  have hrec : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, 2 ≤ k →
      a₁₂_PX (p ^ k) = a₁₂ (p ^ k) - a₁₂ (p ^ (k - 2)) := by
    intro p hp k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel]
    exact (sqMoebiusAF_mul_prime_pow a₁₂ hp).2.2 m
  have hprof : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
      (χ₁ (p : ZMod q₁) = 1 ∧ χ₂ (p : ZMod q₂) = 1 → a₁₂_PX (p ^ k) = ((k : ℂ) + 1) ^ 2) ∧
      (((χ₁ (p : ZMod q₁) = 1 ∧ χ₂ (p : ZMod q₂) = -1) ∨
        (χ₁ (p : ZMod q₁) = -1 ∧ χ₂ (p : ZMod q₂) = 1) ∨
        (χ₁ (p : ZMod q₁) = -1 ∧ χ₂ (p : ZMod q₂) = -1)) →
        a₁₂_PX (p ^ k) = if Even k then 1 else 0) ∧
      ((χ₁ (p : ZMod q₁) = 1 ∧ χ₂ (p : ZMod q₂) = 0) ∨
        (χ₁ (p : ZMod q₁) = 0 ∧ χ₂ (p : ZMod q₂) = 1) →
        a₁₂_PX (p ^ k) = if k = 0 then 1 else 2) ∧
      ((χ₁ (p : ZMod q₁) = -1 ∧ χ₂ (p : ZMod q₂) = 0) ∨
        (χ₁ (p : ZMod q₁) = 0 ∧ χ₂ (p : ZMod q₂) = -1) →
        (1 ≤ k → a₁₂_PX (p ^ k) = 0) ∧ a₁₂_PX (p ^ k) = if k = 0 then 1 else 0) ∧
      (χ₁ (p : ZMod q₁) = 0 ∧ χ₂ (p : ZMod q₂) = 0 →
        a₁₂_PX (p ^ k) = if k ≤ 1 then 1 else 0) := by
    intro p hp k
    have hmul := sqMoebiusAF_mul_prime_pow a₁₂ hp
    have hcf := biquadratic_prime_pow_closed_forms (χ₁ := χ₁) (χ₂ := χ₂) hp
    rcases k with _ | _ | m
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        simp [ha_px_1]
    · have h1p : a₁₂_PX (p ^ 1) = a₁₂ (p ^ 1) := by rw [pow_one]; exact hmul.2.1
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [h1p, (hcf 1).1 h]; push_cast; ring
      · rw [h1p, (hcf 1).2.1 h]; simp
      · rw [h1p, (hcf 1).2.2.1 h]; simp; ring
      · rw [h1p, (hcf 1).2.2.2.1 h]; simp
      · rw [h1p, (hcf 1).2.2.2.2 h]; simp
    · have hm2 := hrec hp (m + 2) (by linarith)
      rw [Nat.add_sub_cancel] at hm2
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [hm2, (hcf (m + 2)).1 h, (hcf m).1 h]; push_cast; ring
      · rw [hm2, (hcf (m + 2)).2.1 h, (hcf m).2.1 h]
        simp only [Nat.even_add]
        by_cases hm : Even m <;> simp [hm]; ring
      · rw [hm2, (hcf (m + 2)).2.2.1 h, (hcf m).2.2.1 h]; push_cast; simp
      · have hval : a₁₂_PX (p ^ (m + 2)) = 0 := by
          rw [hm2, (hcf (m + 2)).2.2.2.1 h, (hcf m).2.2.2.1 h]
          simp only [Nat.even_add]
          by_cases hm : Even m <;> simp [hm]
        exact ⟨fun _ => hval, by simp [hval]⟩
      · rw [hm2, (hcf (m + 2)).2.2.2.2 h, (hcf m).2.2.2.2 h]; simp
  have hpp_nn : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
      0 ≤ a₁₂_PX (p ^ k) ∧ (a₁₂_PX (p ^ k)).re ≤ (a₁₂ (p ^ k)).re := fun {p} hp k => by
    have hnn_le : 0 ≤ a₁₂_PX (p ^ k) → (a₁₂_PX (p ^ k)).re ≤ (a₁₂ (p ^ k)).re := fun _ => by
      rcases lt_or_ge k 2 with hk2 | hk2
      · interval_cases k
        · rw [pow_zero, ha_px_1, ha12_1]
        · rw [pow_one, (sqMoebiusAF_mul_prime_pow a₁₂ hp).2.1]
      · rw [hrec hp k hk2, Complex.sub_re]
        linarith [(Complex.nonneg_iff.mp (ha12_nn (p ^ (k - 2)))).1]
    have hp_val := hprof hp k
    have hnn : 0 ≤ a₁₂_PX (p ^ k) := by
      rcases real_char_trichotomy hχ₁2 (p : ZMod q₁) with hc1 | hc1 | hc1 <;>
        rcases real_char_trichotomy hχ₂2 (p : ZMod q₂) with hc2 | hc2 | hc2
      · rw [hp_val.2.2.2.2 ⟨hc1, hc2⟩]; split_ifs <;> [exact zero_le_one; exact le_rfl]
      · rw [hp_val.2.2.1 (Or.inr ⟨hc1, hc2⟩)]; split_ifs <;> [exact zero_le_one; norm_num]
      · rw [(hp_val.2.2.2.1 (Or.inr ⟨hc1, hc2⟩)).2]; split_ifs <;> [exact zero_le_one; exact le_rfl]
      · rw [hp_val.2.2.1 (Or.inl ⟨hc1, hc2⟩)]; split_ifs <;> [exact zero_le_one; norm_num]
      · rw [hp_val.1 ⟨hc1, hc2⟩]
        rw [show (((k : ℂ) + 1) ^ 2) = ((((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact real_cast_nonneg (by positivity)
      · rw [hp_val.2.1 (Or.inl ⟨hc1, hc2⟩)]; split_ifs <;> [exact zero_le_one; exact le_rfl]
      · rw [(hp_val.2.2.2.1 (Or.inl ⟨hc1, hc2⟩)).2]; split_ifs <;> [exact zero_le_one; exact le_rfl]
      · rw [hp_val.2.1 (Or.inr (Or.inl ⟨hc1, hc2⟩))]; split_ifs <;> [exact zero_le_one; exact le_rfl]
      · rw [hp_val.2.1 (Or.inr (Or.inr ⟨hc1, hc2⟩))]; split_ifs <;> [exact zero_le_one; exact le_rfl]
    exact ⟨hnn, hnn_le hnn⟩
  have hann : ∀ n : ℕ, 0 ≤ a₁₂_PX n ∧ (a₁₂_PX n).re ≤ (a₁₂ n).re := fun n => by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnn : 0 ≤ a₁₂_PX n := by
        rw [hmult_px.multiplicative_factorization _ hn0]
        exact Finset.prod_nonneg fun p hp => (hpp_nn (Nat.prime_of_mem_primeFactors hp) _).1
      have hre_px : (a₁₂_PX n).re = n.factorization.prod fun p k => (a₁₂_PX (p ^ k)).re := by
        rw [hmult_px.multiplicative_factorization _ hn0]
        have heq : (n.factorization.prod fun p k => a₁₂_PX (p ^ k)) =
            ((n.factorization.prod fun p k => (a₁₂_PX (p ^ k)).re : ℝ) : ℂ) := by
          unfold Finsupp.prod
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have h0 := Complex.nonneg_iff.mp (hpp_nn (Nat.prime_of_mem_primeFactors hp) (n.factorization p)).1
          have h0' : (a₁₂_PX (p ^ (n.factorization p))).im = 0 := h0.2.symm
          exact Complex.ext rfl (by rw [Complex.ofReal_im, h0'])
        rw [heq, Complex.ofReal_re]
      have hre_12 : (a₁₂ n).re = n.factorization.prod fun p k => (a₁₂ (p ^ k)).re := by
        rw [hmult12.multiplicative_factorization _ hn0]
        have heq : (n.factorization.prod fun p k => a₁₂ (p ^ k)) =
            ((n.factorization.prod fun p k => (a₁₂ (p ^ k)).re : ℝ) : ℂ) := by
          unfold Finsupp.prod
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have h0 := Complex.nonneg_iff.mp (ha12_nn (p ^ (n.factorization p)))
          have h0' : (a₁₂ (p ^ (n.factorization p))).im = 0 := h0.2.symm
          exact Complex.ext rfl (by rw [Complex.ofReal_im, h0'])
        rw [heq, Complex.ofReal_re]
      have hle : (a₁₂_PX n).re ≤ (a₁₂ n).re := by
        rw [hre_px, hre_12]
        unfold Finsupp.prod
        exact Finset.prod_le_prod₀
          (fun p hp => (Complex.nonneg_iff.mp (hpp_nn (Nat.prime_of_mem_primeFactors hp) (n.factorization p)).1).1)
          (fun p hp => (hpp_nn (Nat.prime_of_mem_primeFactors hp) (n.factorization p)).2)
      exact ⟨hnn, hle⟩
  have hL : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable ↗a₁₂_PX s ∧
      LSeries ↗a₁₂_PX s = (riemannZeta (2 * s))⁻¹ *
        (riemannZeta s * DirichletCharacter.LFunction χ₁ s *
          DirichletCharacter.LFunction χ₂ s * DirichletCharacter.LFunction ψ s) := by
    intro s hs
    obtain ⟨hsq_sum, hsq_eq⟩ := LSeries_sqMoebiusAF (by linarith : (1 / 2 : ℝ) < s.re)
    obtain ⟨h12_sum, h12_eq⟩ := hL12 hs
    exact ⟨ArithmeticFunction.LSeriesSummable_mul hsq_sum h12_sum, by
      dsimp only [a₁₂_PX]
      rw [ArithmeticFunction.LSeries_mul' hsq_sum h12_sum, hsq_eq, h12_eq]⟩
  have habs : LSeries.abscissaOfAbsConv ↗a₁₂_PX ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hs => (hL hs).1
  exact ⟨hmult_px, ha_px_1, hrec, hprof, hann, habs, hL⟩

end

#print axioms toAF
#print axioms sqMoebiusAF
#print axioms biquadratic_dirichlet_coeff_nonneg
#print axioms primeEx_biquadratic_five_profile_nonneg

end ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExBiquadraticProfileEngine