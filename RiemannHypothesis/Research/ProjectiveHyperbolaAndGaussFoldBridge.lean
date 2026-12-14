module

public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import Topologies.GeometricTopologies
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import ExactSpecies.Catalan.CatalanWeightingFunctions
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ProjectiveHyperbolaAndGaussFoldBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ModularSignatures
open ExactFlickerTheorem.Topologies.GeometricTopologies
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge

/-!
# Projective Hyperbola Dual, Pure-Discrete Hyperbola Fold & Gaussian Möbius Projection (`LAW-4`)

Pure-discrete bridge (`0` `ℝ`/`ℂ` imports) connecting `PC-4`/`PC-6`/`PC-7`/`PC-8`, `SGCounter`
`HyperbolaCharacterFold`, and the Gaussian-to-rational ideal Möbius projection:
1. **`PC-6` & `PC-GUARD-3`:** `scaled_fermat_hyperbola_pair` (`(u+d)^2 - (u-d)^2 = 4n`) and
   `pc_guard3_mod4_eq2_parity`.
2. **`PC-4` & `PC-8` + `PC-GUARD-2`:** `gauss_hyperbola_four_branch_rotation`,
   `GaussHyperbolaDivisorPair`, `toNatHyperbolaDivisorPair`, and `N = 25` refinement witness.
3. **Pure-Discrete `HyperbolaCharacterFold` (`LAW-5`-clean):** `QuadMultCharZDiscrete`,
   `epsteinDivisorSumDiscrete`, `epsteinDivisorSumDiscrete_doubled_fold`,
   `hyperbola_pair_of_character_neg_one`, and `epsteinDivisorSumDiscrete_zero_of_character_neg_one`.
4. **`PC-7` Dual Accounting:** `0 ≤ r_4(n) ≤ τ(n)` with exact `r_4(n) = τ(n)` and `r_4(n) = 0` laws.
5. **Gaussian-to-Rational Möbius Projection:** `gaussIdealMoebiusSum`, local prime-power formulas,
   `gaussIdealMoebius_conv_chi4_eq_moebius`, `chi4PrefixQ`, `mertensSum_eq_gaussIdealMoebius_quotient`,
   and exact square-frontier split-prime recursion `mertensSum_eq_primorialHead_sub_two_splitPrimes`.
-/

-- ============================================================================
-- SECTION 1: `PC-6`, `PC-GUARD-3`, `PC-4`, `PC-8` & `PC-GUARD-2`
-- ============================================================================

/-- **`PC-6` (Scaled Parity-Free Fermat Hyperbola):** `(u + d)^2 - (u - d)^2 = 4n`. -/
theorem scaled_fermat_hyperbola_pair {n d u : ℕ} (h : d * u = n) (hle : d ≤ u) :
    ((u + d : ℕ) : ℤ) ^ 2 - ((u - d : ℕ) : ℤ) ^ 2 = 4 * (n : ℤ) := by
  have hsub : ((u - d : ℕ) : ℤ) = (u : ℤ) - (d : ℤ) := Int.ofNat_sub hle
  rw [Nat.cast_add, hsub]
  have hn : (d : ℤ) * (u : ℤ) = (n : ℤ) := by exact_mod_cast h
  linarith [show ((u : ℤ) + (d : ℤ)) ^ 2 - ((u : ℤ) - (d : ℤ)) ^ 2 = 4 * ((d : ℤ) * (u : ℤ)) by ring]

/-- **`PC-GUARD-3` (Unscaled Fermat Parity Obstruction at `n ≡ 2 mod 4`):** -/
theorem pc_guard3_mod4_eq2_parity {n : ℕ} (hn : n % 4 = 2) :
    ∀ d u : ℕ, d * u = n → (u + d) % 2 = 1 := by
  have hn2 : n % 2 = 0 := by
    have hdm := Nat.div_add_mod n 4; rw [hn] at hdm
    rw [show n = 2 * (2 * (n / 4) + 1) by linarith, Nat.mul_mod_right]
  have hn4 : ¬ (4 ∣ n) := fun hd => by have h0 := Nat.mod_eq_zero_of_dvd hd; linarith
  intro d u hdu
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1 <;>
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
  · exact False.elim (hn4 (hdu ▸ Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero hd0) (Nat.dvd_of_mod_eq_zero hu0)))
  · rw [Nat.add_mod, hu1, hd0]
  · rw [Nat.add_mod, hu0, hd1]
  · exfalso
    have h1 : (d * u) % 2 = 1 := by rw [Nat.mul_mod, hd1, hu1]
    rw [hdu, hn2] at h1; exact one_ne_zero h1.symm

/-- **`PC-4` (4-Branch Hyperbola Rotation via `#146` Quarter-Turn Units):** -/
theorem gauss_hyperbola_four_branch_rotation (z : GaussInt) (n : ℤ) (h : (z * z).re = n) :
    ((1 * z) * (1 * z)).re = n ∧
    ((gaussI * z) * (gaussI * z)).re = -n ∧
    (((-1 : GaussInt) * z) * ((-1 : GaussInt) * z)).re = n ∧
    (((-gaussI) * z) * ((-gaussI) * z)).re = -n := by
  refine ⟨by simpa [one_mul] using h, ?_, ?_, ?_⟩
  · rw [show (gaussI * z) * (gaussI * z) = (gaussI * gaussI) * (z * z) by ring, gaussI_sq]; simp [h]
  · rw [show ((-1 : GaussInt) * z) * ((-1 : GaussInt) * z) = z * z by ring]; exact h
  · rw [show ((-gaussI) * z) * ((-gaussI) * z) = (gaussI * gaussI) * (z * z) by ring, gaussI_sq]; simp [h]

/-- **`PC-8` (2D Complex Divisor Hyperbola Pair `α * β = γ`):** -/
structure GaussHyperbolaDivisorPair (γ : GaussInt) where
  α : GaussInt
  β : GaussInt
  h_prod : α * β = γ
  h_le : gaussNormSq α ≤ gaussNormSq β
  deriving DecidableEq, Repr

/-- Exact norm projection from 2D `GaussHyperbolaDivisorPair γ` to `#009` `HyperbolaDivisorPair (N(γ))`. -/
def toNatHyperbolaDivisorPair {γ : GaussInt} (p : GaussHyperbolaDivisorPair γ) :
    HyperbolaDivisorPair (gaussNormSq γ).toNat where
  d := (gaussNormSq p.α).toNat
  u := (gaussNormSq p.β).toNat
  h_prod := Int.ofNat.inj (by
    change (((gaussNormSq p.α).toNat * (gaussNormSq p.β).toNat : ℕ) : ℤ) =
      ((gaussNormSq γ).toNat : ℤ)
    rw [Nat.cast_mul, Int.toNat_of_nonneg (gaussNormSq_nonneg p.α),
      Int.toNat_of_nonneg (gaussNormSq_nonneg p.β),
      Int.toNat_of_nonneg (gaussNormSq_nonneg γ), ← gaussNormSq_mul, p.h_prod])
  h_le := Int.ofNat_le.mp (by
    rw [Int.toNat_of_nonneg (gaussNormSq_nonneg p.α), Int.toNat_of_nonneg (gaussNormSq_nonneg p.β)]
    exact p.h_le)

/-- **`PC-GUARD-2` (Same-Norm `N = 25` Refinement Witness):** `⟨3, 4⟩ = ⟨2, 1⟩²` vs `⟨5, 0⟩ = (-i)⟨2, 1⟩⟨1, 2⟩`. -/
theorem pc_guard2_norm25_refinement_witness :
    gaussNormSq (⟨3, 4⟩ : GaussInt) = 25 ∧ gaussNormSq (⟨5, 0⟩ : GaussInt) = 25 ∧
    (⟨3, 4⟩ : GaussInt) = ⟨2, 1⟩ ^ 2 ∧ (⟨5, 0⟩ : GaussInt) = (-gaussI) * ⟨2, 1⟩ * ⟨1, 2⟩ ∧
    ((⟨1, 2⟩ : GaussInt) ∣ ⟨5, 0⟩ ∧ ¬ ((⟨1, 2⟩ : GaussInt) ∣ ⟨3, 4⟩)) := by
  refine ⟨by unfold gaussNormSq; norm_num, by unfold gaussNormSq; norm_num,
    by rw [sq]; ext <;> simp, by ext <;> simp [gaussI],
    ⟨(-gaussI) * ⟨2, 1⟩, by ext <;> simp [gaussI]⟩, ?_⟩
  rintro ⟨q, hq⟩
  have hre := congrArg GaussInt.re hq; have him := congrArg GaussInt.im hq
  simp only [gauss_mul_re, gauss_mul_im] at hre him
  have h5 : 5 * q.re = 11 := by linarith
  rcases le_or_gt q.re 2 with hle | hgt <;> linarith

-- ============================================================================
-- SECTION 2: PURE-DISCRETE `HyperbolaCharacterFold` & `PC-7` DUAL ACCOUNTING
-- ============================================================================

/-- Pure-discrete quadratic multiplicative character contract on `ℤ` (`0` `ℝ`/`ℂ` imports). -/
structure QuadMultCharZDiscrete (χ : ℤ → ℤ) : Prop where
  map_one : χ 1 = 1
  map_mul : ∀ a b : ℕ, χ ((a * b : ℕ) : ℤ) = χ (a : ℤ) * χ (b : ℤ)
  prime_vals : ∀ p : ℕ, Nat.Prime p → χ (p : ℤ) = 1 ∨ χ (p : ℤ) = -1 ∨ χ (p : ℤ) = 0

def epsteinDivisorSumDiscrete (χ : ℤ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, χ (d : ℤ)

theorem epsteinDivisorSumDiscrete_doubled_fold (χ : ℤ → ℤ) (n : ℕ) :
    ∑ a ∈ n.divisorsAntidiagonal, (χ (a.1 : ℤ) + χ (a.2 : ℤ)) =
      2 * epsteinDivisorSumDiscrete χ n := by
  rw [Finset.sum_add_distrib, two_mul, epsteinDivisorSumDiscrete]
  exact congrArg₂ (· + ·)
    (Nat.sum_divisorsAntidiagonal (fun d _ => χ (d : ℤ)))
    (Nat.sum_divisorsAntidiagonal' (fun _ u => χ (u : ℤ)))

theorem hyperbola_pair_of_character_neg_one {χ : ℤ → ℤ} (hχ : QuadMultCharZDiscrete χ)
    {d u n : ℕ} (hdu : d * u = n) (hn : χ (n : ℤ) = -1) :
    χ (d : ℤ) + χ (u : ℤ) = 0 ∧ d ≠ u := by
  have hsign : χ (d : ℤ) * χ (u : ℤ) = -1 := by rw [← hχ.map_mul, hdu, hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hsign with ⟨hd, hu⟩ | ⟨hd, hu⟩ <;>
    exact ⟨by linarith, fun h => by subst u; linarith⟩

theorem epsteinDivisorSumDiscrete_zero_of_character_neg_one {χ : ℤ → ℤ}
    (hχ : QuadMultCharZDiscrete χ) {n : ℕ} (hn : χ (n : ℤ) = -1) :
    epsteinDivisorSumDiscrete χ n = 0 := by
  have hzero : ∑ a ∈ n.divisorsAntidiagonal, (χ (a.1 : ℤ) + χ (a.2 : ℤ)) = 0 :=
    Finset.sum_eq_zero fun a ha =>
      (hyperbola_pair_of_character_neg_one hχ (Nat.mem_divisorsAntidiagonal.mp ha).1 hn).1
  rw [epsteinDivisorSumDiscrete_doubled_fold] at hzero
  linarith

theorem chi4Int_isQuadMultCharZDiscrete : QuadMultCharZDiscrete chi4Int where
  map_one := by norm_num [chi4Int]
  map_mul a b := by
    have hcast : ∀ m : ℕ, chi4Int (m : ℤ) = chi4Nat m := fun m => by
      rw [chi4Int_natCast]; unfold chi4Nat; simp only [beq_iff_eq]
    rw [hcast (a * b), hcast a, hcast b, chi4Nat_mul]
  prime_vals p _ := by unfold chi4Int; split_ifs <;> simp

private lemma chiZ_disc_pow {χ : ℤ → ℤ} (hχ : QuadMultCharZDiscrete χ) (a k : ℕ) :
    χ ((a ^ k : ℕ) : ℤ) = (χ (a : ℤ)) ^ k := by
  induction k with
  | zero => simpa only [pow_zero, Nat.cast_one] using hχ.map_one
  | succ k ih => rw [pow_succ, hχ.map_mul, ih, pow_succ]

private lemma geom_neg_one_sum_disc (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), (-1 : ℤ) ^ j = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have h1 : (-1 : ℤ) ^ k = 1 := by
        rw [show k = 2 * (k / 2) by have := Nat.div_add_mod k 2; linarith, pow_mul]; norm_num
      rw [hk0, Nat.add_mod, hk0, h1]; norm_num
    · have h1 : (-1 : ℤ) ^ k = -1 := by
        rw [show k = 2 * (k / 2) + 1 by have := Nat.div_add_mod k 2; linarith, pow_add, pow_mul, pow_one]; norm_num
      rw [hk1, Nat.add_mod, hk1, h1]; norm_num

theorem epsteinDivisorSumDiscrete_primePow {χ : ℤ → ℤ} (hχ : QuadMultCharZDiscrete χ)
    {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    0 ≤ epsteinDivisorSumDiscrete χ (p ^ e) ∧
    (χ (p : ℤ) = 1 → epsteinDivisorSumDiscrete χ (p ^ e) = (e : ℤ) + 1) ∧
    (χ (p : ℤ) = -1 → epsteinDivisorSumDiscrete χ (p ^ e) = if e % 2 = 0 then 1 else 0) ∧
    (χ (p : ℤ) = 0 → epsteinDivisorSumDiscrete χ (p ^ e) = 1) := by
  have hsum : epsteinDivisorSumDiscrete χ (p ^ e) = ∑ j ∈ Finset.range (e + 1), (χ (p : ℤ)) ^ j := by
    unfold epsteinDivisorSumDiscrete
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by simpa only [Function.Embedding.coeFn_mk] using chiZ_disc_pow hχ p j
  have hsp : χ (p : ℤ) = 1 → epsteinDivisorSumDiscrete χ (p ^ e) = (e : ℤ) + 1 := fun h1 => by rw [hsum]; simp [h1]
  have hin : χ (p : ℤ) = -1 → epsteinDivisorSumDiscrete χ (p ^ e) = if e % 2 = 0 then 1 else 0 :=
    fun hm1 => by rw [hsum, hm1, geom_neg_one_sum_disc]
  have hrm : χ (p : ℤ) = 0 → epsteinDivisorSumDiscrete χ (p ^ e) = 1 := fun h0 => by
    rw [hsum, h0, Finset.sum_range_succ']
    have hz : ∑ x ∈ Finset.range e, (0 : ℤ) ^ (x + 1) = 0 := Finset.sum_eq_zero fun x _ => by simp [pow_succ]
    rw [hz, pow_zero, zero_add]
  refine ⟨?_, hsp, hin, hrm⟩
  rcases hχ.prime_vals p hp with h1 | hm1 | h0
  · rw [hsp h1]; linarith [Int.natCast_nonneg e]
  · rw [hin hm1]; split_ifs <;> norm_num
  · rw [hrm h0]; norm_num

theorem epsteinDivisorSumDiscrete_mul_of_coprime {χ : ℤ → ℤ} (hχ : QuadMultCharZDiscrete χ)
    {a b : ℕ} (hcop : Nat.Coprime a b) :
    epsteinDivisorSumDiscrete χ (a * b) =
      epsteinDivisorSumDiscrete χ a * epsteinDivisorSumDiscrete χ b := by
  unfold epsteinDivisorSumDiscrete
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  rcases eq_or_ne b 0 with rfl | hb0; · simp
  have hprod : ∑ d ∈ (a * b).divisors, χ (d : ℤ) =
      ∑ p ∈ a.divisors ×ˢ b.divisors, χ ((p.1 * p.2 : ℕ) : ℤ) := by
    refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hp'.1)
        (Nat.dvd_of_mem_divisors hp'.2), Nat.mul_ne_zero ha0 hb0⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_product.mp hp₁; have h2 := Finset.mem_product.mp hp₂
      have hc1 : Nat.Coprime p₁.1 p₂.2 :=
        hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h1.1) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors h2.2)
      have hc2 : Nat.Coprime p₂.1 p₁.2 :=
        hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h2.1) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors h1.2)
      have hp1 : p₁.1 = p₂.1 := dvd_antisymm
        (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p₁.1 p₁.2))
        (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p₂.1 p₂.2))
      exact Prod.ext hp1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h2.1) (hp1 ▸ heq))
    · intro d hd
      obtain ⟨k, m, hk, hm, hkm⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
      exact ⟨(k, m), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk, ha0⟩, Nat.mem_divisors.mpr ⟨hm, hb0⟩⟩, hkm⟩
    · intro _ _; rfl
  rw [hprod, Finset.sum_product, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => hχ.map_mul x y

theorem epsteinDivisorSumDiscrete_nonneg {χ : ℤ → ℤ} (hχ : QuadMultCharZDiscrete χ) :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ epsteinDivisorSumDiscrete χ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · unfold epsteinDivisorSumDiscrete; simp [hχ.map_one]
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      have he1 : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp (by linarith) (Nat.minFac_dvd n)
      have hm1 : 1 ≤ n / p ^ n.factorization p := Nat.div_pos (Nat.ordProj_le p (by linarith)) (pow_pos hp.pos _)
      have hlt : n / p ^ n.factorization p < n := Nat.div_lt_self (by linarith) (one_lt_pow₀ hp.one_lt (by linarith))
      have hmul := epsteinDivisorSumDiscrete_mul_of_coprime hχ
        (a := p ^ n.factorization p) (b := n / p ^ n.factorization p)
        ((Nat.coprime_ordCompl hp (by linarith)).pow_left (n.factorization p))
      rw [Nat.ordProj_mul_ordCompl_eq_self n p] at hmul
      rw [hmul]
      exact mul_nonneg (epsteinDivisorSumDiscrete_primePow hχ hp _).1 (ih _ hlt hm1)

private lemma chi4Int_le_one (x : ℤ) : chi4Int x ≤ 1 := by
  unfold chi4Int; split_ifs <;> norm_num

private lemma prime_mod4_cases {p : ℕ} (hp : Nat.Prime p) :
    p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
  rcases Nat.mod_two_eq_zero_or_one p with hp2 | hp2
  · exact Or.inl ((Nat.Prime.even_iff hp).mp (Nat.even_iff.mpr hp2))
  · have hm : (p % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4), hp2]
    have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
    match hr : p % 4 with
    | 0 => exfalso; rw [hr] at hm; norm_num at hm
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exfalso; rw [hr] at hm; norm_num at hm
    | 3 => exact Or.inr (Or.inr rfl)
    | k + 4 => exfalso; rw [hr] at hlt; linarith

private lemma chi4Int_of_mod4_eq1 {p : ℕ} (hp4 : p % 4 = 1) : chi4Int (p : ℤ) = 1 := by
  have hp2 : p % 2 ≠ 0 := by rw [← Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4), hp4]; norm_num
  rw [chi4Int_natCast]; simp [hp2, hp4]

private lemma chi4Int_of_mod4_eq3 {p : ℕ} (hp3 : p % 4 = 3) : chi4Int (p : ℤ) = -1 := by
  have hp2 : p % 2 ≠ 0 := by rw [← Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4), hp3]; norm_num
  rw [chi4Int_natCast]; simp [hp2, hp3]

/-- **`PC-7` (Elliptic Norm Circle vs. Hyperbolic Divisor Dual Accounting):** -/
theorem elliptic_circle_vs_hyperbolic_divisor_dual {n : ℕ} (hn : 1 ≤ n) :
    (0 ≤ epsteinDivisorSumDiscrete chi4Int n ∧
      epsteinDivisorSumDiscrete chi4Int n ≤ (n.divisors.card : ℤ)) ∧
    (epsteinDivisorSumDiscrete chi4Int n = (n.divisors.card : ℤ) ↔
      ∀ p ∈ n.primeFactors, p % 4 = 1) ∧
    (epsteinDivisorSumDiscrete chi4Int n = 0 ↔
      ∃ p ∈ n.primeFactors, p % 4 = 3 ∧ Odd (n.factorization p)) := by
  have hle : epsteinDivisorSumDiscrete chi4Int n ≤ (n.divisors.card : ℤ) := by
    unfold epsteinDivisorSumDiscrete
    calc ∑ d ∈ n.divisors, chi4Int (d : ℤ) ≤ ∑ _d ∈ n.divisors, (1 : ℤ) :=
          Finset.sum_le_sum fun d _ => chi4Int_le_one _
      _ = (n.divisors.card : ℤ) := by simp
  have heq_card : epsteinDivisorSumDiscrete chi4Int n = (n.divisors.card : ℤ) ↔
      ∀ p ∈ n.primeFactors, p % 4 = 1 := by
    have hsum_iff : epsteinDivisorSumDiscrete chi4Int n = (n.divisors.card : ℤ) ↔
        ∀ d ∈ n.divisors, chi4Int (d : ℤ) = 1 := by
      unfold epsteinDivisorSumDiscrete
      rw [show (n.divisors.card : ℤ) = ∑ _d ∈ n.divisors, (1 : ℤ) by simp,
        show (∑ d ∈ n.divisors, chi4Int (d : ℤ) = ∑ _d ∈ n.divisors, (1 : ℤ)) ↔
          ∑ d ∈ n.divisors, ((1 : ℤ) - chi4Int (d : ℤ)) = 0 by rw [Finset.sum_sub_distrib, sub_eq_zero, eq_comm],
        Finset.sum_eq_zero_iff_of_nonneg (fun d _ => sub_nonneg.mpr (chi4Int_le_one _))]
      exact forall₂_congr fun d _ => by rw [sub_eq_zero, eq_comm]
    rw [hsum_iff]
    constructor
    · intro hall p hp
      have hc := hall p (Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, by linarith⟩)
      rw [chi4Int_natCast] at hc
      by_cases h2 : p % 2 = 0
      · rw [ite_eq_left h2] at hc; norm_num at hc
      · rw [ite_eq_right h2] at hc
        by_cases h4 : p % 4 = 1
        · exact h4
        · rw [ite_eq_right h4] at hc; norm_num at hc
    · intro hall d hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd; have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      induction d using Nat.strongRecOn with
      | _ d ih =>
        rcases eq_or_lt_of_le hd1 with rfl | hd2
        · exact chi4Int_isQuadMultCharZDiscrete.map_one
        · set p := d.minFac; have hp : Nat.Prime p := Nat.minFac_prime (by linarith); have hpd := Nat.minFac_dvd d
          have hpc := chi4Int_of_mod4_eq1 (hall p (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd hdn, by linarith⟩))
          have hd_div_mem : d / p ∈ n.divisors :=
            Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd hpd) hdn, by linarith⟩
          have ih_val := ih (d / p) (Nat.div_lt_self (by linarith) hp.one_lt) hd_div_mem
            (Nat.div_pos (Nat.le_of_dvd (by linarith) hpd) hp.pos) (dvd_trans (Nat.div_dvd_of_dvd hpd) hdn)
          rw [← Nat.mul_div_cancel' hpd, chi4Int_isQuadMultCharZDiscrete.map_mul, hpc, ih_val, mul_one]
  have hzero : ∀ m : ℕ, 1 ≤ m →
      (epsteinDivisorSumDiscrete chi4Int m = 0 ↔
        ∃ p ∈ m.primeFactors, p % 4 = 3 ∧ Odd (m.factorization p)) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro hm1
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · unfold epsteinDivisorSumDiscrete; simp [chi4Int_isQuadMultCharZDiscrete.map_one]
      · set p := m.minFac; have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
        set e := m.factorization p
        have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by linarith) (Nat.minFac_dvd m)
        set m' := m / p ^ e
        have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.ordProj_le p (by linarith)) (pow_pos hp.pos _)
        have hm'_lt : m' < m := Nat.div_lt_self (by linarith) (one_lt_pow₀ hp.one_lt (by linarith))
        have hmul_m : p ^ e * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
        have hmul_ep := epsteinDivisorSumDiscrete_mul_of_coprime chi4Int_isQuadMultCharZDiscrete
          (a := p ^ e) (b := m') ((Nat.coprime_ordCompl hp (by linarith)).pow_left e)
        rw [hmul_m] at hmul_ep
        have hndvd_m' : ¬ (p ∣ m') := Nat.not_dvd_ordCompl hp (by linarith)
        have hpf_eq : ∀ q : ℕ, q ∈ m.primeFactors ↔ q = p ∨ q ∈ m'.primeFactors := fun q => by
          rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
          refine ⟨fun ⟨hq, hqm, _⟩ => (hq.dvd_mul.mp (hmul_m ▸ hqm)).elim
              (fun hqp => Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)))
              (fun hqm' => Or.inr ⟨hq, hqm', by linarith⟩), ?_⟩
          rintro (rfl | ⟨hq, hqm', _⟩)
          · exact ⟨hp, Nat.minFac_dvd m, by linarith⟩
          · exact ⟨hq, dvd_trans hqm' ⟨p ^ e, by rw [← hmul_m, mul_comm]⟩, by linarith⟩
        have hfact_m' : ∀ q ∈ m'.primeFactors, m.factorization q = m'.factorization q := fun q hq => by
          have hqn : q ≠ p := fun hqp => hndvd_m' (hqp ▸ (Nat.mem_primeFactors.mp hq).2.1)
          dsimp only [m']
          rw [Nat.factorization_ordCompl m p, Finsupp.erase_ne hqn]
        have hpe_zero : epsteinDivisorSumDiscrete chi4Int (p ^ e) = 0 ↔ p % 4 = 3 ∧ Odd e := by
          obtain ⟨_, hsp, hin, hrm⟩ := epsteinDivisorSumDiscrete_primePow chi4Int_isQuadMultCharZDiscrete hp e
          rcases prime_mod4_cases hp with hp2 | hp1 | hp3
          · rw [hp2] at hrm ⊢; rw [hrm (by norm_num [chi4Int])]; norm_num
          · rw [hsp (chi4Int_of_mod4_eq1 hp1)]
            exact ⟨fun h => False.elim (by linarith [Int.natCast_nonneg e]), fun ⟨h3, _⟩ => False.elim (by linarith)⟩
          · rw [hin (chi4Int_of_mod4_eq3 hp3), hp3]; simp only [true_and, Nat.odd_iff]
            rcases Nat.mod_two_eq_zero_or_one e with he0 | he1 <;> [rw [he0]; rw [he1]] <;> simp
        rw [hmul_ep, Int.mul_eq_zero, hpe_zero, ih m' hm'_lt hm'1]
        refine ⟨fun h => h.elim (fun ⟨hp3, hodd⟩ => ⟨p, (hpf_eq p).mpr (Or.inl rfl), hp3, hodd⟩)
            (fun ⟨q, hqm', hq3, hqodd⟩ => ⟨q, (hpf_eq q).mpr (Or.inr hqm'), hq3, (hfact_m' q hqm').symm ▸ hqodd⟩), ?_⟩
        rintro ⟨q, hqm, hq3, hqodd⟩
        rcases (hpf_eq q).mp hqm with rfl | hqm'
        · exact Or.inl ⟨hq3, hqodd⟩
        · exact Or.inr ⟨q, hqm', hq3, (hfact_m' q hqm') ▸ hqodd⟩
  exact ⟨⟨epsteinDivisorSumDiscrete_nonneg chi4Int_isQuadMultCharZDiscrete n hn, hle⟩, heq_card, hzero n hn⟩

-- ============================================================================
-- SECTION 3: GAUSSIAN-TO-RATIONAL MÖBIUS PROJECTION & SPLIT-PRIME RECURSION
-- ============================================================================

def chi4AF : ArithmeticFunction ℤ :=
  ⟨fun n => chi4Int (n : ℤ), by simp [chi4Int]⟩

theorem isMultiplicative_chi4AF : chi4AF.IsMultiplicative :=
  ⟨by norm_num [chi4AF, chi4Int], fun _ => chi4Int_isQuadMultCharZDiscrete.map_mul _ _⟩

/-- Gaussian ideal Möbius sum `b(n) = ∑_{N(I)=n} μ_K(I) = (μ * (μ · χ₋₄))(n)`. -/
def gaussIdealMoebiusSum : ArithmeticFunction ℤ :=
  ArithmeticFunction.moebius * (ArithmeticFunction.moebius.pmul chi4AF)

theorem isMultiplicative_gaussIdealMoebiusSum : gaussIdealMoebiusSum.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.mul
    (ArithmeticFunction.isMultiplicative_moebius.pmul isMultiplicative_chi4AF)

/-- Exact Dirichlet convolution identity `b * χ₋₄ = μ`. -/
theorem gaussIdealMoebius_conv_chi4_eq_moebius :
    gaussIdealMoebiusSum * chi4AF = ArithmeticFunction.moebius := by
  have hinv : ArithmeticFunction.moebius.pmul chi4AF * chi4AF = 1 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    rw [ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius.pmul chi4AF) x.1 * chi4AF x.2 =
          (ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta x.2 : ℤ)) * chi4AF n := by
      intro x hx
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, hne⟩
      have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hmul ▸ hne)
      rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.zeta_apply_ne hx2, Nat.cast_one, mul_one]
      change ArithmeticFunction.moebius x.1 * chi4Int (x.1 : ℤ) * chi4Int (x.2 : ℤ) =
        ArithmeticFunction.moebius x.1 * chi4Int (n : ℤ)
      rw [mul_assoc, ← chi4Int_isQuadMultCharZDiscrete.map_mul x.1 x.2, hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hmz : ∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta x.2 : ℤ) =
          (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply]
    rw [hmz, ArithmeticFunction.moebius_mul_coe_zeta]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [isMultiplicative_chi4AF.map_one]
    · simp [hn1]
  unfold gaussIdealMoebiusSum
  rw [mul_assoc, hinv, mul_one]

/-- Exact prime-power evaluation of `gaussIdealMoebiusSum` (`p = 2`: `1,-1,0`; `1 (4)`: `1,-2,1,0`; `3 (4)`: `1,0,-1,0`). -/
theorem gaussIdealMoebiusSum_prime_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    (k = 0 → gaussIdealMoebiusSum (p ^ k) = 1) ∧
    (k = 1 → gaussIdealMoebiusSum (p ^ k) = -1 - chi4Int (p : ℤ)) ∧
    (k = 2 → gaussIdealMoebiusSum (p ^ k) = chi4Int (p : ℤ)) ∧
    (3 ≤ k → gaussIdealMoebiusSum (p ^ k) = 0) := by
  have hsum : gaussIdealMoebiusSum (p ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        ArithmeticFunction.moebius (p ^ (k - j)) *
          (ArithmeticFunction.moebius (p ^ j) * chi4AF (p ^ j)) := by
    unfold gaussIdealMoebiusSum
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
      (f := fun x y => ArithmeticFunction.moebius x * (ArithmeticFunction.moebius.pmul chi4AF) y),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
      rw [show p ^ k = p ^ j * p ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk],
        Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
    simp only [Function.Embedding.coeFn_mk, hdiv, ArithmeticFunction.pmul_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [isMultiplicative_gaussIdealMoebiusSum.map_one]
  · rintro rfl
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp, isMultiplicative_chi4AF.map_one]
    change (-1 : ℤ) * (1 * 1) + 1 * (-1 * chi4Int (p : ℤ)) = -1 - chi4Int (p : ℤ)
    ring
  · rintro rfl
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hmp2 : ArithmeticFunction.moebius (p ^ 2) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by norm_num)]; norm_num
    simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by norm_num, Nat.sub_self, pow_zero, pow_one,
      hmp2, ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      zero_mul, mul_zero, zero_add, add_zero]
    change (-1 : ℤ) * (-1 * chi4Int (p : ℤ)) = chi4Int (p : ℤ)
    ring
  · intro hk3
    rw [hsum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_or_gt j 1 with hj1 | hj2
    · have hkj2 : 2 ≤ k - j := Nat.le_sub_of_add_le (by linarith)
      have hkj0 : k - j ≠ 0 := by linarith
      have hkj1 : k - j ≠ 1 := by linarith
      have hm0 : ArithmeticFunction.moebius (p ^ (k - j)) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp hkj0, ite_eq_right hkj1]
      rw [hm0, zero_mul]
    · have hj0 : j ≠ 0 := by linarith
      have hj1 : j ≠ 1 := by linarith
      have hm0 : ArithmeticFunction.moebius (p ^ j) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp hj0, ite_eq_right hj1]
      rw [hm0, zero_mul, mul_zero]

def chi4PrefixQ (k : ℕ) : ℤ :=
  ∑ t ∈ Finset.Icc 1 k, chi4Int (t : ℤ)

theorem chi4PrefixQ_eq_ite (k : ℕ) :
    chi4PrefixQ k = if k % 4 = 1 ∨ k % 4 = 2 then 1 else 0 := by
  induction k with
  | zero => unfold chi4PrefixQ; simp
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim (fun h => Or.inl h) fun h => Or.inr ⟨h1, Nat.lt_succ_iff.mp h⟩,
        fun h => h.elim (fun h => h ▸ ⟨by linarith, le_rfl⟩) fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩⟩
    unfold chi4PrefixQ at ih ⊢
    rw [hins, Finset.sum_insert (by simp), ih]
    have hdm : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
    have hlt4 : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    match hk : k % 4 with
    | 0 =>
      have hk14 : (k + 1) % 4 = 1 := by rw [show k + 1 = 1 + (k / 4) * 4 by linarith, Nat.add_mul_mod_self_right]
      rw [hk14, chi4Int_of_mod4_eq1 hk14]; norm_num
    | 1 =>
      have hk14 : (k + 1) % 4 = 2 := by rw [show k + 1 = 2 + (k / 4) * 4 by linarith, Nat.add_mul_mod_self_right]
      have hk12 : (k + 1) % 2 = 0 := by rw [← Nat.mod_mod_of_dvd (k + 1) (by norm_num : 2 ∣ 4), hk14]
      rw [hk14, chi4Int_natCast]; simp [hk12]
    | 2 =>
      have hk14 : (k + 1) % 4 = 3 := by rw [show k + 1 = 3 + (k / 4) * 4 by linarith, Nat.add_mul_mod_self_right]
      rw [hk14, chi4Int_of_mod4_eq3 hk14]; norm_num
    | 3 =>
      have hk14 : (k + 1) % 4 = 0 := by rw [show k + 1 = (k / 4 + 1) * 4 by linarith, Nat.mul_mod_left]
      have hk12 : (k + 1) % 2 = 0 := by rw [← Nat.mod_mod_of_dvd (k + 1) (by norm_num : 2 ∣ 4), hk14]
      rw [hk14, chi4Int_natCast]; simp [hk12]
    | m + 4 => exfalso; rw [hk] at hlt4; linarith

def mertensSum (X : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℤ)

theorem mertensSum_eq_gaussIdealMoebius_quotient (X : ℕ) :
    mertensSum X = ∑ n ∈ Finset.Icc 1 X, gaussIdealMoebiusSum n * chi4PrefixQ (X / n) := by
  unfold mertensSum
  have hioc : ∀ N : ℕ, Finset.Icc 1 N = Finset.Ioc 0 N := fun N => by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  rw [hioc X]
  have hconv : ∀ n : ℕ, (ArithmeticFunction.moebius n : ℤ) = (gaussIdealMoebiusSum * chi4AF) n :=
    fun n => by rw [gaussIdealMoebius_conv_chi4_eq_moebius]
  simp_rw [hconv]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ← hioc X]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← hioc (X / n)]; rfl

def primorialHeadSum (X : ℕ) : ℤ :=
  let w := isqrtExec X
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, p = 2 ∨ p ≤ w),
    gaussIdealMoebiusSum n * chi4PrefixQ (X / n)

def splitPrimesAboveSqrt (X : ℕ) : Finset ℕ :=
  (Finset.Icc (isqrtExec X + 1) X).filter (fun p => Nat.Prime p ∧ p % 4 = 1)

/-- Exact square-frontier split-prime recursion `M(X) = F_w(X) - 2 ∑_{√X < p ≤ X, p ≡ 1 (4)} M(⌊X/p⌋)`. -/
theorem mertensSum_eq_primorialHead_sub_two_splitPrimes (X : ℕ) :
    mertensSum X = primorialHeadSum X - 2 * ∑ p ∈ splitPrimesAboveSqrt X, mertensSum (X / p) := by
  set w := isqrtExec X
  have hX_lt : X < (w + 1) * (w + 1) := (isqrtExec_spec X).2
  let g : ℕ → ℤ := fun n => gaussIdealMoebiusSum n * chi4PrefixQ (X / n)
  rw [mertensSum_eq_gaussIdealMoebius_quotient X,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => ∀ p ∈ n.primeFactors, p = 2 ∨ p ≤ w) g]
  change primorialHeadSum X + _ = _
  set Tail := (Finset.Icc 1 X).filter (fun n => ¬ (∀ p ∈ n.primeFactors, p = 2 ∨ p ≤ w))
  set TailSplit := Tail.filter (fun n => ∃ p ∈ splitPrimesAboveSqrt X, p ∣ n)
  have hsub_zero : ∑ n ∈ TailSplit, g n = ∑ n ∈ Tail, g n := by
    refine Finset.sum_subset (Finset.filter_subset _ Tail) fun n hnT hnTS => ?_
    have hn_mem := Finset.mem_filter.mp hnT; have hn_icc := Finset.mem_Icc.mp hn_mem.1
    have hn_ex : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ w + 1 ≤ p := by
      by_contra hnone; apply hn_mem.2; intro p hp
      by_cases hp2 : p = 2; · exact Or.inl hp2
      · right; by_contra hgt; exact hnone ⟨p, hp, hp2, Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)⟩
    rcases hn_ex with ⟨p, hp_pf, hp2, hpw⟩
    have hp_pr := (Nat.mem_primeFactors.mp hp_pf).1; have hpn := (Nat.mem_primeFactors.mp hp_pf).2.1
    have hp3 : p % 4 = 3 := by
      rcases prime_mod4_cases hp_pr with h | hp1 | h
      · exact False.elim (hp2 h)
      · exact False.elim (hnTS (Finset.mem_filter.mpr ⟨hnT, p, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hpw, le_trans (Nat.le_of_dvd hn_icc.1 hpn) hn_icc.2⟩, hp_pr, hp1⟩, hpn⟩))
      · exact h
    have hnot_sq : ¬ (p ^ 2 ∣ n) := fun hsq => by
      have hle : p * p ≤ n := by rw [← sq]; exact Nat.le_of_dvd hn_icc.1 hsq
      nlinarith
    have he1 : n.factorization p = 1 := by
      have h1 := hp_pr.factorization_pos_of_dvd (by linarith) hpn
      have hlt2 : n.factorization p < 2 := by
        by_contra hge2; exact hnot_sq ((hp_pr.pow_dvd_iff_le_factorization (by linarith)).mpr (Nat.le_of_not_gt hge2))
      linarith
    have hgm : gaussIdealMoebiusSum n = 0 := by
      have hcop : Nat.Coprime (p ^ 1) (n / p ^ 1) := by rw [← he1]; exact (Nat.coprime_ordCompl hp_pr (by linarith)).pow_left _
      have hmul_n : p ^ 1 * (n / p ^ 1) = n := by rw [← he1]; exact Nat.ordProj_mul_ordCompl_eq_self n p
      rw [← hmul_n, isMultiplicative_gaussIdealMoebiusSum.map_mul_of_coprime hcop,
        (gaussIdealMoebiusSum_prime_pow hp_pr 1).2.1 rfl, chi4Int_of_mod4_eq3 hp3]; norm_num
    dsimp only [g]; rw [hgm, zero_mul]
  have hbij : ∑ n ∈ TailSplit, g n =
      ∑ p ∈ splitPrimesAboveSqrt X, ∑ k ∈ Finset.Icc 1 (X / p), g (p * k) := by
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (pk : (p : ℕ) × ℕ) _ => pk.1 * pk.2) ?_ ?_ ?_ ?_).symm
    · rintro ⟨p, k⟩ hpk
      rcases Finset.mem_sigma.mp hpk with ⟨hpS, hkI⟩
      have hp_f := Finset.mem_filter.mp hpS; have hp_icc := Finset.mem_Icc.mp hp_f.1
      have hp_pr := hp_f.2.1; have hk_icc := Finset.mem_Icc.mp hkI
      have hpk1 : 1 ≤ p * k := Nat.mul_pos hp_pr.pos hk_icc.1
      have hpkX : p * k ≤ X := le_trans (Nat.mul_le_mul_left p hk_icc.2) (Nat.mul_div_le X p)
      have hp_ne2 : p ≠ 2 := fun h2 => by rw [h2] at hp_f; norm_num at hp_f
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpk1, hpkX⟩, fun hall => ?_⟩,
        p, hpS, dvd_mul_right p k⟩
      rcases hall p (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_right p k, by linarith⟩) with h2 | hle
      · exact hp_ne2 h2
      · linarith [hp_icc.1]
    · rintro ⟨p₁, k₁⟩ h₁ ⟨p₂, k₂⟩ h₂ heq
      rcases Finset.mem_sigma.mp h₁ with ⟨hpS₁, _⟩; rcases Finset.mem_sigma.mp h₂ with ⟨hpS₂, hk₂⟩
      have hp₁ := (Finset.mem_filter.mp hpS₁).2.1; have hp₂ := (Finset.mem_filter.mp hpS₂).2.1
      have hw₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS₁).1).1
      have hw₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS₂).1).1
      by_cases hpeq : p₁ = p₂
      · subst hpeq; exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hp₁.pos heq))
      · exfalso
        rcases hp₁.dvd_mul.mp (heq ▸ dvd_mul_right p₁ k₁) with h12 | hk12
        · exact hpeq ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h12)
        · have hp1_le := le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hk₂).1 hk12) (Finset.mem_Icc.mp hk₂).2
          have hmul_le : p₁ * p₂ ≤ X :=
            le_trans (Nat.mul_le_mul_right p₂ hp1_le) (by rw [mul_comm]; exact Nat.mul_div_le X p₂)
          nlinarith
    · intro n hnTS
      have hn_f := Finset.mem_filter.mp hnTS; have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_f.1).1
      rcases hn_f.2 with ⟨p, hpS, hpn⟩
      exact ⟨⟨p, n / p⟩, Finset.mem_sigma.mpr ⟨hpS, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hn_icc.1 hpn) (Finset.mem_filter.mp hpS).2.1.pos,
          Nat.div_le_div_right hn_icc.2⟩⟩, Nat.mul_div_cancel' hpn⟩
    · intro _ _; rfl
  have hsum_p : (∑ p ∈ splitPrimesAboveSqrt X, ∑ k ∈ Finset.Icc 1 (X / p), g (p * k)) =
      -2 * ∑ p ∈ splitPrimesAboveSqrt X, mertensSum (X / p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hpS => ?_
    have hp_f := Finset.mem_filter.mp hpS; have hp_icc := Finset.mem_Icc.mp hp_f.1
    have hp_pr := hp_f.2.1; have hp4 := hp_f.2.2
    rw [mertensSum_eq_gaussIdealMoebius_quotient (X / p), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hkI => ?_
    have hk_icc := Finset.mem_Icc.mp hkI
    have hpkX : p * k ≤ X := le_trans (Nat.mul_le_mul_left p hk_icc.2) (Nat.mul_div_le X p)
    have hcop : Nat.Coprime p k := hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk_icc.1 (by nlinarith [hp_icc.1]))
    have hbp : gaussIdealMoebiusSum p = -2 := by
      have h1 := (gaussIdealMoebiusSum_prime_pow hp_pr 1).2.1 rfl
      rw [pow_one] at h1; rw [h1, chi4Int_of_mod4_eq1 hp4]; norm_num
    dsimp only [g]; rw [isMultiplicative_gaussIdealMoebiusSum.map_mul_of_coprime hcop, hbp, ← Nat.div_div_eq_div_mul X p k]; ring
  rw [← hsub_zero, hbij, hsum_p]; ring

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ProjectiveHyperbolaAndGaussFoldBridge
