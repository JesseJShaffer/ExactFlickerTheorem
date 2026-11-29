module

public import Goldbach.Research.PairedContinuation.WheelOrthogonalSplitEngine
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachVarianceStabilization

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WheelOrthogonalSplitEngine

/-!
# `G2.67` — Goldbach Modular Variance Stabilization (`LAW-4` Pure Discrete)

Pure-discrete (`ℕ / ℤ / ℚ`, `LAW-4` and `LAW-5` clean) second-moment stabilization of `nuAdmWheel W E`:
1. Exact prime-power first & second moments over even targets `nuAdmEvenWheel W m = nuAdmWheel W (2 * m)`
   (plus the odd-wheel corollary over all `E < W`).
2. Coprime CRT multiplicativity with `(hW₁ : 1 ≤ W₁) (hW₂ : 1 ≤ W₂)` guards and the full wheel identity
   `sampleSecondMomentRatioQ (nuAdmEvenWheel W) W = modVarianceFactorQ W`.
3. Exact radical invariance (`W₁.primeFactors = W₂.primeFactors ⇒ modVarianceFactorQ W₁ = modVarianceFactorQ W₂`),
   unifying `5# = 30`, `5! = 120`, `6! = 720` and `7# = 210`, `7! = 5040`.
4. Stronger multiplicative telescoping barrier `prod_primeVarFactorQ_lt_telescopeBarrierQ`:
   for `J ≥ 2` and any finite set `S` of odd primes `≥ 2 * J + 1`,
   `∏ p ∈ S, (1 + 1 / (p - 1) ^ 3) < 1 + 1 / (16 * J * (J - 1))`.
5. **Formal Guardrail (`GB-GUARD-22`):** `modVarianceFactorQ W` (`≤ 2` globally) stabilizes the
   **major-arc singular-series second moment**. Unconditional Goldbach closure still requires
   controlling the minor-arc / orthogonal residual convolution of `wheelResidQ` (`G2.65`).
-/

-- SECTION 1: DEFINITIONS (`ℕ / ℚ`)

def oddPrimeFactors (W : ℕ) : Finset ℕ := W.primeFactors.filter (fun p => p ≠ 2)
def primeVarFactorQ (p : ℕ) : ℚ := 1 + 1 / (((p : ℚ) - 1) ^ 3)
def modVarianceFactorQ (W : ℕ) : ℚ := ∏ p ∈ oddPrimeFactors W, primeVarFactorQ p
def modRelVarianceQ (W : ℕ) : ℚ := modVarianceFactorQ W - 1
def nuAdmEvenWheel (W m : ℕ) : ℕ := nuAdmWheel W (2 * m)
def sampleSumQ (f : ℕ → ℕ) (W : ℕ) : ℚ := ∑ m ∈ Finset.range W, (f m : ℚ)
def sampleSqSumQ (f : ℕ → ℕ) (W : ℕ) : ℚ := ∑ m ∈ Finset.range W, ((f m : ℚ) ^ 2)
def sampleSecondMomentRatioQ (f : ℕ → ℕ) (W : ℕ) : ℚ :=
  ((W : ℚ) * sampleSqSumQ f W) / (sampleSumQ f W ^ 2)
def sampleRelVarianceQ (f : ℕ → ℕ) (W : ℕ) : ℚ := sampleSecondMomentRatioQ f W - 1
def telescopeBarrierQ (J : ℕ) : ℚ := 1 + 1 / (16 * (J : ℚ) * ((J : ℚ) - 1))

-- SECTION 2: PERIODICITY & PRIME-POWER SECOND-MOMENT IDENTITIES

private theorem mod_add_sub_eq_mod (W E a : ℕ) (ha : a < W) :
    (E + W - a) % W = ((E % W) + W - a) % W := by
  have ha1 : a ≤ E + W := le_trans ha.le (Nat.le_add_left _ _)
  have ha2 : a ≤ E % W + W := le_trans ha.le (Nat.le_add_left _ _)
  have hmod_z : (((E + W - a : ℕ) : ℤ) % (W : ℤ)) = (((E % W + W - a : ℕ) : ℤ) % (W : ℤ)) := by
    have hz1 : ((E + W - a : ℕ) : ℤ) = (E : ℤ) + (W : ℤ) - (a : ℤ) := by
      have := Int.ofNat_sub ha1; push_cast at this; exact this
    have hz2 : ((E % W + W - a : ℕ) : ℤ) = ((E % W : ℕ) : ℤ) + (W : ℤ) - (a : ℤ) := by
      have := Int.ofNat_sub ha2; push_cast at this; exact this
    rw [hz1, hz2, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hda : (E : ℤ) = (W : ℤ) * ((E / W : ℕ) : ℤ) + ((E % W : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod E W).symm
    have hdiff : ((E : ℤ) + (W : ℤ) - (a : ℤ)) - (((E % W : ℕ) : ℤ) + (W : ℤ) - (a : ℤ)) =
        (W : ℤ) * ((E / W : ℕ) : ℤ) := by linarith
    rw [hdiff]; exact Int.emod_eq_zero_of_dvd (dvd_mul_right _ _)
  exact_mod_cast hmod_z

theorem nuAdmWheel_mod_eq (W E : ℕ) : nuAdmWheel W E = nuAdmWheel W (E % W) := by
  unfold nuAdmWheel; congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rwa [← mod_add_sub_eq_mod W E a h1]⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rwa [mod_add_sub_eq_mod W E a h1]⟩⟩

private theorem dvd_two_mul_iff_dvd_of_odd_prime {p m : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    p ∣ 2 * m ↔ p ∣ m :=
  ⟨fun h => (hp.dvd_mul.mp h).elim
    (fun h2 => absurd ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one) hp2) id,
   fun hm => dvd_mul_of_dvd_right hm 2⟩

private theorem sum_range_pow_nuAdmEvenWheel_prime_pow (p e k : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e) :
    ∑ m ∈ Finset.range (p ^ e), ((nuAdmEvenWheel (p ^ e) m : ℚ) ^ k) =
      if p = 2 then ((p ^ e : ℕ) : ℚ) * (((2 : ℚ) ^ (e - 1)) ^ k)
      else ((p ^ (e - 1) : ℕ) : ℚ) * (((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1)) ^ k) +
        ((p ^ (e - 1) * (p - 1) : ℕ) : ℚ) * (((p : ℚ) ^ (e - 1) * ((p : ℚ) - 2)) ^ k) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hconst : ∀ m, (nuAdmEvenWheel (2 ^ e) m : ℚ) = (2 : ℚ) ^ (e - 1) := fun m => by
      unfold nuAdmEvenWheel; rw [nuAdmWheel_prime_pow 2 e (2 * m) Nat.prime_two he]
      simp only [dvd_mul_right, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]; norm_num
    simp only [↓reduceIte]
    simp_rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · simp only [hp2, ↓reduceIte]
    have hpe : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
    have hdvd : ((Finset.range (p ^ e)).filter (fun m => p ∣ m)).card = p ^ (e - 1) := by
      rw [← Finset.card_range (p ^ (e - 1))]
      refine (Finset.card_bij (fun k _ => k * p) ?_ ?_ ?_).symm
      · intro j hj; rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hpe]; exact Nat.mul_lt_mul_of_pos_right hj hp.pos), dvd_mul_left p j⟩
      · intro _ _ _ _ h; exact Nat.mul_right_cancel hp.pos h
      · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm; rcases hm.2 with ⟨j, rfl⟩
        refine ⟨p * j / p, Finset.mem_range.mpr ?_, by rw [Nat.mul_div_cancel_left _ hp.pos, mul_comm]⟩
        rw [Nat.mul_div_cancel_left _ hp.pos]; rw [hpe, mul_comm (p ^ (e - 1)) p] at hm
        exact Nat.lt_of_mul_lt_mul_left hm.1
    have hnot : ((Finset.range (p ^ e)).filter (fun m => ¬ p ∣ m)).card = p ^ (e - 1) * (p - 1) := by
      have hs : (Finset.range (p ^ e)).filter (fun m => ¬ p ∣ m) =
          Finset.range (p ^ e) \ (Finset.range (p ^ e)).filter (fun m => p ∣ m) := by ext m; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hs, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range, hdvd, hpe, ← Nat.mul_sub_one]
    have hp_ge3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hterm : ∀ m, ((nuAdmEvenWheel (p ^ e) m : ℚ) ^ k) =
        if p ∣ m then ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1)) ^ k else ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 2)) ^ k := fun m => by
      unfold nuAdmEvenWheel; rw [nuAdmWheel_prime_pow p e (2 * m) hp he]
      by_cases hm : p ∣ m
      · have h2m : p ∣ 2 * m := (dvd_two_mul_iff_dvd_of_odd_prime hp hp2).mpr hm
        simp only [h2m, hm, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]; rw [Nat.cast_sub (by linarith)]; norm_num
      · have h2m : ¬ p ∣ 2 * m := fun h => hm ((dvd_two_mul_iff_dvd_of_odd_prime hp hp2).mp h)
        simp only [h2m, hm, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]; rw [Nat.cast_sub (by linarith)]; norm_num
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hdvd, hnot]

theorem sum_nuAdmEvenWheel_prime_pow (p e : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e) :
    sampleSumQ (nuAdmEvenWheel (p ^ e)) (p ^ e) =
      if p = 2 then ((2 : ℚ) ^ e) * ((2 : ℚ) ^ (e - 1)) else ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1)) ^ 2 := by
  have h := sum_range_pow_nuAdmEvenWheel_prime_pow p e 1 hp he
  simp only [pow_one] at h; unfold sampleSumQ; rw [h]
  by_cases hp2 : p = 2
  · subst hp2; simp
  · have hp_ge3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    simp only [hp2, ↓reduceIte]; push_cast; rw [Nat.cast_sub (by linarith)]; norm_num; ring

theorem sum_sq_nuAdmEvenWheel_prime_pow (p e : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e) :
    sampleSqSumQ (nuAdmEvenWheel (p ^ e)) (p ^ e) =
      if p = 2 then ((2 : ℚ) ^ e) * (((2 : ℚ) ^ (e - 1)) ^ 2)
      else (p : ℚ) ^ (3 * (e - 1)) * ((p : ℚ) - 1) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) := by
  have h := sum_range_pow_nuAdmEvenWheel_prime_pow p e 2 hp he
  unfold sampleSqSumQ; rw [h]
  by_cases hp2 : p = 2
  · subst hp2; simp
  · have hp_ge3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    simp only [hp2, ↓reduceIte]; push_cast; rw [Nat.cast_sub (by linarith)]; norm_num; ring

theorem sampleSecondMomentRatioQ_nuAdmEvenWheel_prime_pow (p e : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e) :
    sampleSecondMomentRatioQ (nuAdmEvenWheel (p ^ e)) (p ^ e) = if p = 2 then 1 else primeVarFactorQ p := by
  unfold sampleSecondMomentRatioQ
  rw [sum_nuAdmEvenWheel_prime_pow p e hp he, sum_sq_nuAdmEvenWheel_prime_pow p e hp he]
  by_cases hp2 : p = 2
  · subst hp2; simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have hne : ((2 : ℚ) ^ e * (2 : ℚ) ^ (e - 1)) ≠ 0 := by positivity
    field_simp
  · simp only [hp2, ↓reduceIte, primeVarFactorQ, Nat.cast_pow]
    have hp_ge3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
    have hpow_e : (p : ℚ) ^ e = (p : ℚ) ^ (e - 1) * (p : ℚ) := by rw [← pow_succ, Nat.sub_add_cancel he]
    have hpow3 : (p : ℚ) ^ (3 * (e - 1)) = ((p : ℚ) ^ (e - 1)) ^ 3 := by rw [mul_comm, pow_mul]
    rw [hpow_e, hpow3]; field_simp [(by linarith : (p : ℚ) ≠ 0), (by linarith : (p : ℚ) - 1 ≠ 0)]; ring

-- SECTION 3: CRT MULTIPLICATIVITY & FULL WHEEL VARIANCE IDENTITY

private theorem sum_range_mul_prod_of_coprime (f g : ℕ → ℚ) (W₁ W₂ : ℕ)
    (hW1 : 1 ≤ W₁) (hW2 : 1 ≤ W₂) (hcop : Nat.Coprime W₁ W₂) :
    ∑ m ∈ Finset.range (W₁ * W₂), f (m % W₁) * g (m % W₂) =
      (∑ r₁ ∈ Finset.range W₁, f r₁) * (∑ r₂ ∈ Finset.range W₂, g r₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun m _ => (m % W₁, m % W₂)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m _; exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hW1), Finset.mem_range.mpr (Nat.mod_lt m hW2)⟩
  · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_range] at hm₁ hm₂
    have hmod : m₁ ≡ m₂ [MOD W₁ * W₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    change m₁ % (W₁ * W₂) = m₂ % (W₁ * W₂) at hmod
    rwa [Nat.mod_eq_of_lt hm₁, Nat.mod_eq_of_lt hm₂] at hmod
  · rintro ⟨r₁, r₂⟩ hmem; simp only [Finset.mem_product, Finset.mem_range] at hmem
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop r₁ r₂
    refine ⟨k % (W₁ * W₂), Finset.mem_range.mpr (Nat.mod_lt k (Nat.mul_pos hW1 hW2)), Prod.ext ?_ ?_⟩
    · have h1 : k % (W₁ * W₂) % W₁ = k % W₁ := Nat.mod_mod_of_dvd k (dvd_mul_right W₁ W₂)
      change k % W₁ = r₁ % W₁ at hk1; rw [h1, hk1, Nat.mod_eq_of_lt hmem.1]
    · have h2 : k % (W₁ * W₂) % W₂ = k % W₂ := Nat.mod_mod_of_dvd k (dvd_mul_left W₂ W₁)
      change k % W₂ = r₂ % W₂ at hk2; rw [h2, hk2, Nat.mod_eq_of_lt hmem.2]

private theorem sum_pow_nuAdmEvenWheel_mul_of_coprime (k W₁ W₂ : ℕ)
    (hW1 : 1 ≤ W₁) (hW2 : 1 ≤ W₂) (hcop : Nat.Coprime W₁ W₂) :
    ∑ m ∈ Finset.range (W₁ * W₂), ((nuAdmEvenWheel (W₁ * W₂) m : ℚ) ^ k) =
      (∑ r₁ ∈ Finset.range W₁, ((nuAdmEvenWheel W₁ r₁ : ℚ) ^ k)) *
        (∑ r₂ ∈ Finset.range W₂, ((nuAdmEvenWheel W₂ r₂ : ℚ) ^ k)) := by
  have hterm : ∀ m, ((nuAdmEvenWheel (W₁ * W₂) m : ℚ) ^ k) =
      ((nuAdmEvenWheel W₁ (m % W₁) : ℚ) ^ k) * ((nuAdmEvenWheel W₂ (m % W₂) : ℚ) ^ k) := fun m => by
    unfold nuAdmEvenWheel
    rw [nuAdmWheel_mul_of_coprime W₁ W₂ (2 * m) hcop]
    have h1 : nuAdmWheel W₁ (2 * m) = nuAdmWheel W₁ (2 * (m % W₁)) := by
      rw [nuAdmWheel_mod_eq W₁ (2 * m), ← Nat.mul_mod_mod 2 m W₁, ← nuAdmWheel_mod_eq]
    have h2 : nuAdmWheel W₂ (2 * m) = nuAdmWheel W₂ (2 * (m % W₂)) := by
      rw [nuAdmWheel_mod_eq W₂ (2 * m), ← Nat.mul_mod_mod 2 m W₂, ← nuAdmWheel_mod_eq]
    rw [h1, h2]; push_cast; ring
  simp_rw [hterm]
  exact sum_range_mul_prod_of_coprime
    (fun r => (nuAdmEvenWheel W₁ r : ℚ) ^ k) (fun r => (nuAdmEvenWheel W₂ r : ℚ) ^ k) W₁ W₂ hW1 hW2 hcop

theorem sampleSecondMomentRatioQ_nuAdmEvenWheel_mul_of_coprime (W₁ W₂ : ℕ)
    (hW1 : 1 ≤ W₁) (hW2 : 1 ≤ W₂) (hcop : Nat.Coprime W₁ W₂) :
    sampleSecondMomentRatioQ (nuAdmEvenWheel (W₁ * W₂)) (W₁ * W₂) =
      sampleSecondMomentRatioQ (nuAdmEvenWheel W₁) W₁ *
        sampleSecondMomentRatioQ (nuAdmEvenWheel W₂) W₂ := by
  unfold sampleSecondMomentRatioQ sampleSumQ sampleSqSumQ
  have hs := sum_pow_nuAdmEvenWheel_mul_of_coprime 1 W₁ W₂ hW1 hW2 hcop
  have hsq := sum_pow_nuAdmEvenWheel_mul_of_coprime 2 W₁ W₂ hW1 hW2 hcop
  simp only [pow_one] at hs
  rw [hs, hsq]; push_cast; ring

private theorem modVarianceFactorQ_mul_of_coprime {W₁ W₂ : ℕ}
    (hW1 : 1 ≤ W₁) (hW2 : 1 ≤ W₂) (hcop : Nat.Coprime W₁ W₂) :
    modVarianceFactorQ (W₁ * W₂) = modVarianceFactorQ W₁ * modVarianceFactorQ W₂ := by
  unfold modVarianceFactorQ oddPrimeFactors
  rw [Nat.primeFactors_mul (by linarith) (by linarith), Finset.filter_union]
  exact Finset.prod_union (Finset.disjoint_filter_filter (Nat.Coprime.disjoint_primeFactors hcop))

private theorem modVarianceFactorQ_prime_pow (p e : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e) :
    modVarianceFactorQ (p ^ e) = if p = 2 then 1 else primeVarFactorQ p := by
  unfold modVarianceFactorQ oddPrimeFactors
  rw [Nat.primeFactors_pow p (by linarith), hp.primeFactors]
  by_cases hp2 : p = 2
  · subst hp2; simp [Finset.filter_singleton]
  · simp [hp2, Finset.filter_singleton]

theorem sampleSecondMomentRatioQ_nuAdmEvenWheel_eq_modVarianceFactorQ :
    ∀ W : ℕ, 1 ≤ W → sampleSecondMomentRatioQ (nuAdmEvenWheel W) W = modVarianceFactorQ W
  | W, hW => by
    rcases eq_or_lt_of_le hW with rfl | hW1
    · have h0 : nuAdmEvenWheel 1 0 = 1 := by unfold nuAdmEvenWheel nuAdmWheel; simp
      simp [sampleSecondMomentRatioQ, sampleSumQ, sampleSqSumQ, h0, modVarianceFactorQ, oddPrimeFactors]
    · set p := W.minFac
      have hW0 : W ≠ 0 := by linarith
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith : W ≠ 1)
      have he : 1 ≤ W.factorization p := Nat.Prime.factorization_pos_of_dvd hp hW0 (Nat.minFac_dvd W)
      let A := p ^ W.factorization p
      let B := W / p ^ W.factorization p
      have hAB : A * B = W := Nat.ordProj_mul_ordCompl_eq_self W p
      have hA_ge2 : 2 ≤ A := le_trans hp.two_le (Nat.le_self_pow (by linarith) p)
      have hB_pos : 1 ≤ B := Nat.ordCompl_pos p hW0
      have hB_lt : B < W := by
        calc B = 1 * B := (one_mul B).symm
          _ < A * B := Nat.mul_lt_mul_of_pos_right hA_ge2 hB_pos
          _ = W := hAB
      have hcop : Nat.Coprime A B := (Nat.coprime_ordCompl hp hW0).pow_left (W.factorization p)
      rw [← hAB, sampleSecondMomentRatioQ_nuAdmEvenWheel_mul_of_coprime A B (by linarith) hB_pos hcop,
        modVarianceFactorQ_mul_of_coprime (by linarith) hB_pos hcop,
        sampleSecondMomentRatioQ_nuAdmEvenWheel_prime_pow p (W.factorization p) hp he,
        modVarianceFactorQ_prime_pow p (W.factorization p) hp he,
        sampleSecondMomentRatioQ_nuAdmEvenWheel_eq_modVarianceFactorQ B hB_pos]
termination_by W => W

theorem sampleRelVarianceQ_nuAdmEvenWheel_eq_modRelVarianceQ {W : ℕ} (hW : 1 ≤ W) :
    sampleRelVarianceQ (nuAdmEvenWheel W) W = modRelVarianceQ W := by
  unfold sampleRelVarianceQ modRelVarianceQ; rw [sampleSecondMomentRatioQ_nuAdmEvenWheel_eq_modVarianceFactorQ W hW]

theorem sampleSecondMomentRatioQ_nuAdmWheel_eq_modVarianceFactorQ_of_odd {W : ℕ} (hW : 1 ≤ W) (hodd : W % 2 = 1) :
    sampleSecondMomentRatioQ (nuAdmWheel W) W = modVarianceFactorQ W := by
  have hev : W + 1 = 2 * (W / 2 + 1) := by have := Nat.div_add_mod W 2; rw [hodd] at this; linarith
  have hhalf : 2 * ((W + 1) / 2) = W + 1 := by
    have h2 : (W + 1) / 2 = W / 2 + 1 := by rw [hev, Nat.mul_div_right _ zero_lt_two]
    rw [h2, hev]
  have hmul_inv : ∀ x, (x * (W + 1)) % W = x % W := fun x => by
    rw [mul_add, mul_one, add_comm (x * W) x, Nat.add_mul_mod_self_right]
  have h_sum_eq : ∀ g : ℕ → ℚ, ∑ m ∈ Finset.range W, g ((2 * m) % W) = ∑ E ∈ Finset.range W, g E := fun g => by
    refine Finset.sum_bij (fun m _ => (2 * m) % W) (fun m _ => Finset.mem_range.mpr (Nat.mod_lt _ hW))
      ?_ (fun E hE => ⟨(E * ((W + 1) / 2)) % W, Finset.mem_range.mpr (Nat.mod_lt _ hW), ?_⟩) (fun _ _ => rfl)
    · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_range] at hm₁ hm₂
      have h1 : (2 * m₁ * ((W + 1) / 2)) % W = m₁ := by rw [mul_assoc, mul_left_comm 2 m₁ _, hhalf, hmul_inv, Nat.mod_eq_of_lt hm₁]
      have h2 : (2 * m₂ * ((W + 1) / 2)) % W = m₂ := by rw [mul_assoc, mul_left_comm 2 m₂ _, hhalf, hmul_inv, Nat.mod_eq_of_lt hm₂]
      calc m₁ = ((2 * m₁) % W * ((W + 1) / 2)) % W := by rw [Nat.mod_mul_mod, h1]
        _ = ((2 * m₂) % W * ((W + 1) / 2)) % W := by rw [heq]
        _ = m₂ := by rw [Nat.mod_mul_mod, h2]
    · rw [Finset.mem_range] at hE; rw [Nat.mul_mod_mod, mul_left_comm 2 E _, hhalf, hmul_inv, Nat.mod_eq_of_lt hE]
  rw [← sampleSecondMomentRatioQ_nuAdmEvenWheel_eq_modVarianceFactorQ W hW]
  unfold sampleSecondMomentRatioQ sampleSumQ sampleSqSumQ nuAdmEvenWheel
  have h1 : ∀ m, (nuAdmWheel W (2 * m) : ℚ) = (nuAdmWheel W ((2 * m) % W) : ℚ) := fun m =>
    congrArg (fun x : ℕ => (x : ℚ)) (nuAdmWheel_mod_eq W (2 * m))
  simp_rw [h1]; rw [h_sum_eq (fun E => (nuAdmWheel W E : ℚ)), h_sum_eq (fun E => (nuAdmWheel W E : ℚ) ^ 2)]

-- SECTION 4: RADICAL INVARIANCE & STEP MONOTONICITY

theorem oddPrimeFactors_eq_of_primeFactors_eq {W₁ W₂ : ℕ} (h : W₁.primeFactors = W₂.primeFactors) :
    oddPrimeFactors W₁ = oddPrimeFactors W₂ := by unfold oddPrimeFactors; rw [h]
theorem modVarianceFactorQ_eq_of_primeFactors_eq {W₁ W₂ : ℕ} (h : W₁.primeFactors = W₂.primeFactors) :
    modVarianceFactorQ W₁ = modVarianceFactorQ W₂ := by unfold modVarianceFactorQ; rw [oddPrimeFactors_eq_of_primeFactors_eq h]
theorem modRelVarianceQ_eq_of_primeFactors_eq {W₁ W₂ : ℕ} (h : W₁.primeFactors = W₂.primeFactors) :
    modRelVarianceQ W₁ = modRelVarianceQ W₂ := by unfold modRelVarianceQ; rw [modVarianceFactorQ_eq_of_primeFactors_eq h]

theorem modVarianceFactorQ_30_120_720 :
    modVarianceFactorQ 30 = modVarianceFactorQ 120 ∧ modVarianceFactorQ 120 = modVarianceFactorQ 720 := by
  have hpf120 : (120 : ℕ).primeFactors = (30 : ℕ).primeFactors := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, show (120 : ℕ) = 2 ^ 3 * 3 * 5 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow 2 (by norm_num)]
  have hpf720 : (720 : ℕ).primeFactors = (120 : ℕ).primeFactors := by
    rw [show (120 : ℕ) = 2 ^ 3 * 3 * 5 by norm_num, show (720 : ℕ) = 2 ^ 4 * 3 ^ 2 * 5 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num)]
  exact ⟨modVarianceFactorQ_eq_of_primeFactors_eq hpf120.symm, modVarianceFactorQ_eq_of_primeFactors_eq hpf720.symm⟩

theorem modVarianceFactorQ_210_5040 : modVarianceFactorQ 210 = modVarianceFactorQ 5040 := by
  have hcop30 : Nat.Coprime 30 7 := (Nat.prime_seven.coprime_iff_not_dvd.mpr (by norm_num)).symm
  have hcop720 : Nat.Coprime 720 7 := (Nat.prime_seven.coprime_iff_not_dvd.mpr (by norm_num)).symm
  rw [show (210 : ℕ) = 30 * 7 by norm_num, show (5040 : ℕ) = 720 * 7 by norm_num,
    modVarianceFactorQ_mul_of_coprime (by norm_num) (by norm_num) hcop30,
    modVarianceFactorQ_mul_of_coprime (by norm_num) (by norm_num) hcop720, modVarianceFactorQ_30_120_720.1, modVarianceFactorQ_30_120_720.2]

private theorem one_le_primeVarFactorQ {p : ℕ} (hp : 2 ≤ p) : 1 ≤ primeVarFactorQ p := by
  unfold primeVarFactorQ
  have : (0 : ℚ) ≤ (p : ℚ) - 1 := by exact_mod_cast (by linarith : 0 ≤ (p : ℤ) - 1)
  have : 0 ≤ 1 / (((p : ℚ) - 1) ^ 3) := by positivity
  linarith

private theorem prod_le_prod_rat {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem prod_le_prod_subset_rat {ι : Type*} (s t : Finset ι) (hsub : s ⊆ t)
    (f : ι → ℚ) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  have h1 : ∀ u : Finset ι, (∀ i ∈ u, 1 ≤ f i) → 1 ≤ ∏ i ∈ u, f i := fun u hu => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hu a (Finset.mem_insert_self a s))
        (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))
  rw [← Finset.prod_sdiff hsub]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hsub hi)))
    (h1 (t \ s) fun i hi => hf i (Finset.sdiff_subset hi))

theorem modVarianceFactorQ_mul_prime_of_not_dvd {W p : ℕ} (hW : 1 ≤ W)
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hnd : ¬ p ∣ W) :
    modVarianceFactorQ (W * p) = modVarianceFactorQ W * primeVarFactorQ p := by
  rw [modVarianceFactorQ_mul_of_coprime hW hp.pos (hp.coprime_iff_not_dvd.mpr hnd).symm]
  have hp1 := modVarianceFactorQ_prime_pow p 1 hp (le_refl 1)
  rw [pow_one] at hp1; simp [hp1, hp_odd]

theorem modVarianceFactorQ_mono_of_dvd {W₁ W₂ : ℕ} (hW₂ : 1 ≤ W₂) (hdvd : W₁ ∣ W₂) :
    modVarianceFactorQ W₁ ≤ modVarianceFactorQ W₂ := by
  unfold modVarianceFactorQ
  exact prod_le_prod_subset_rat _ _ (fun p hp => by
    simp only [oddPrimeFactors, Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
    exact ⟨⟨hp.1.1, dvd_trans hp.1.2.1 hdvd, Nat.ne_of_gt hW₂⟩, hp.2⟩) _ fun p hp => by
      simp only [oddPrimeFactors, Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact one_le_primeVarFactorQ hp.1.1.two_le

-- SECTION 5: STRONGER MULTIPLICATIVE TELESCOPING BARRIER & `GB-GUARD-22`

private theorem one_lt_telescopeBarrierQ {j : ℕ} (hj : 2 ≤ j) : 1 < telescopeBarrierQ j := by
  unfold telescopeBarrierQ
  have hjQ : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
  have hden : 0 < 16 * (j : ℚ) * ((j : ℚ) - 1) := by nlinarith
  linarith [div_pos zero_lt_one hden]

theorem primeVarFactorQ_le_telescope_step {j p : ℕ} (hj : 2 ≤ j) (hp : 2 * j + 1 ≤ p) :
    primeVarFactorQ p ≤ telescopeBarrierQ j / telescopeBarrierQ (j + 1) := by
  unfold primeVarFactorQ telescopeBarrierQ
  have hjQ : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
  have hpQ : (2 * (j : ℚ) + 1) ≤ (p : ℚ) := by exact_mod_cast hp
  have hcube : 8 * (j : ℚ) ^ 3 ≤ ((p : ℚ) - 1) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) (by linarith : 2 * (j : ℚ) ≤ (p : ℚ) - 1) 3; linarith
  have h1 : 1 + 1 / ((p : ℚ) - 1) ^ 3 ≤ 1 + 1 / (8 * (j : ℚ) ^ 3) := by
    linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) hcube]
  refine le_trans h1 ?_
  push_cast
  let x : ℚ := (j : ℚ)
  have hx2 : 2 ≤ x := hjQ
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hx_add : x + 1 ≠ 0 := by linarith
  have hnext_pos : 0 < 1 + 1 / (16 * (x + 1) * (x + 1 - 1)) := by
    have : 0 < x := by linarith
    have : 0 < x + 1 := by linarith
    have : 0 < x + 1 - 1 := by linarith
    positivity
  change 1 + 1 / (8 * x ^ 3) ≤ (1 + 1 / (16 * x * (x - 1))) / (1 + 1 / (16 * (x + 1) * (x + 1 - 1)))
  rw [le_div_iff₀ hnext_pos, ← sub_nonneg]
  have hident : (1 + 1 / (16 * x * (x - 1))) -
      (1 + 1 / (8 * x ^ 3)) * (1 + 1 / (16 * (x + 1) * (x + 1 - 1))) =
      (15 * x + 1) / (128 * x ^ 4 * (x - 1) * (x + 1)) := by
    field_simp [hx0, hx1, hx_add]; ring
  rw [hident]
  have : 0 < x - 1 := by linarith
  positivity

private theorem prod_Ico_div_telescope (f : ℕ → ℚ) (hf : ∀ k, f k ≠ 0) :
    ∀ J K : ℕ, J ≤ K → ∏ j ∈ Finset.Ico J K, (f j / f (j + 1)) = f J / f K := by
  intro J K hJK
  induction K, hJK using Nat.le_induction with
  | base => simp [hf J]
  | succ K hJK ih => rw [Finset.prod_Ico_succ_top hJK, ih]; field_simp [hf K, hf (K + 1)]

theorem prod_primeVarFactorQ_lt_telescopeBarrierQ {J : ℕ} (hJ : 2 ≤ J)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ p % 2 = 1 ∧ 2 * J + 1 ≤ p) :
    ∏ p ∈ S, primeVarFactorQ p < telescopeBarrierQ J := by
  by_cases hne : S = ∅
  · subst hne; simpa using one_lt_telescopeBarrierQ hJ
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  let f : ℕ → ℕ := fun p => (p - 1) / 2
  let K : ℕ := S.sup f + 1
  have hfp_eq : ∀ p ∈ S, 2 * f p + 1 = p := fun p hp => by
    obtain ⟨_, hodd, _⟩ := hS p hp
    have hd := Nat.div_add_mod p 2; rw [hodd] at hd
    have hsub : p - 1 = 2 * (p / 2) := Nat.sub_eq_of_eq_add hd.symm
    have hfp : f p = p / 2 := by dsimp only [f]; rw [hsub, Nat.mul_div_right _ zero_lt_two]
    linarith
  have hmap_mem : ∀ p ∈ S, f p ∈ Finset.Ico J K := fun p hp => by
    rw [Finset.mem_Ico]; have hfp := hfp_eq p hp; have hge := (hS p hp).2.2
    exact ⟨by linarith, Nat.lt_succ_of_le (Finset.le_sup hp)⟩
  have hinj : Set.InjOn f S := fun p₁ hp₁ p₂ hp₂ heq => by
    have h1 := hfp_eq p₁ hp₁; have h2 := hfp_eq p₂ hp₂; linarith [congrArg (2 * ·) heq]
  have h_le_image : ∏ p ∈ S, primeVarFactorQ p ≤
      ∏ j ∈ S.image f, (telescopeBarrierQ j / telescopeBarrierQ (j + 1)) := by
    rw [Finset.prod_image hinj]
    refine prod_le_prod_rat S _ _ (fun p hp => by linarith [one_le_primeVarFactorQ (hS p hp).1.two_le])
      fun p hp => primeVarFactorQ_le_telescope_step (le_trans hJ (Finset.mem_Ico.mp (hmap_mem p hp)).1)
        (le_of_eq (hfp_eq p hp))
  have h_le_ico : ∏ j ∈ S.image f, (telescopeBarrierQ j / telescopeBarrierQ (j + 1)) ≤
      ∏ j ∈ Finset.Ico J K, (telescopeBarrierQ j / telescopeBarrierQ (j + 1)) := by
    refine prod_le_prod_subset_rat _ _ (fun j hj => by
      rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩; exact hmap_mem p hp) _ fun j hj => ?_
    have hj_ge : 2 ≤ j := le_trans hJ (Finset.mem_Ico.mp hj).1
    rw [one_le_div (lt_trans zero_lt_one (one_lt_telescopeBarrierQ (by linarith)))]
    unfold telescopeBarrierQ
    have hjQ : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj_ge
    have hden1 : 0 < 16 * (j : ℚ) * ((j : ℚ) - 1) := by nlinarith
    have hden2 : 16 * (j : ℚ) * ((j : ℚ) - 1) ≤ 16 * ((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) - 1) := by
      push_cast; nlinarith
    linarith [div_le_div_of_nonneg_left zero_le_one hden1 hden2]
  have hJK : J ≤ K := by
    obtain ⟨p₀, hp₀⟩ := hS_ne
    exact le_trans (Finset.mem_Ico.mp (hmap_mem p₀ hp₀)).1 (Finset.mem_Ico.mp (hmap_mem p₀ hp₀)).2.le
  let g : ℕ → ℚ := fun k => if 2 ≤ k then telescopeBarrierQ k else 1
  have hg_ne : ∀ k, g k ≠ 0 := fun k => by
    dsimp [g]; split_ifs with hk
    · exact ne_of_gt (lt_trans zero_lt_one (one_lt_telescopeBarrierQ hk))
    · exact one_ne_zero
  have h_ico_val : ∏ j ∈ Finset.Ico J K, (telescopeBarrierQ j / telescopeBarrierQ (j + 1)) =
      telescopeBarrierQ J / telescopeBarrierQ K := by
    have hcongr : ∏ j ∈ Finset.Ico J K, (telescopeBarrierQ j / telescopeBarrierQ (j + 1)) =
        ∏ j ∈ Finset.Ico J K, (g j / g (j + 1)) := Finset.prod_congr rfl fun j hj => by
      have hj2 : 2 ≤ j := le_trans hJ (Finset.mem_Ico.mp hj).1
      simp only [g, hj2, ↓reduceIte, show 2 ≤ j + 1 by linarith]
    rw [hcongr, prod_Ico_div_telescope g hg_ne J K hJK]
    simp only [g, hJ, ↓reduceIte, le_trans hJ hJK]
  exact lt_of_le_of_lt (le_trans h_le_image h_le_ico) (h_ico_val ▸
    div_lt_self (lt_trans zero_lt_one (one_lt_telescopeBarrierQ hJ))
      (one_lt_telescopeBarrierQ (le_trans hJ hJK)))

theorem modVarianceFactorQ_le_two (W : ℕ) : modVarianceFactorQ W ≤ 2 := by
  let S₃ := (oddPrimeFactors W).filter (fun p => p = 3)
  let S₅ := (oddPrimeFactors W).filter (fun p => p ≠ 3)
  have hunion : S₃ ∪ S₅ = oddPrimeFactors W := by
    ext p; dsimp only [S₃, S₅]; by_cases hp3 : p = 3 <;> simp [hp3]
  have hsplit : modVarianceFactorQ W = (∏ p ∈ S₃, primeVarFactorQ p) * (∏ p ∈ S₅, primeVarFactorQ p) := by
    unfold modVarianceFactorQ; rw [← hunion, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  have h3_le : ∏ p ∈ S₃, primeVarFactorQ p ≤ 9 / 8 := by
    by_cases h3 : 3 ∈ S₃
    · have hS₃ : S₃ = {3} := by
        ext p; simp only [S₃, Finset.mem_filter, Finset.mem_singleton] at h3 ⊢
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨h3.1, rfl⟩⟩
      rw [hS₃, Finset.prod_singleton]; unfold primeVarFactorQ; norm_num
    · have hS₃ : S₃ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => h3 ((Finset.mem_filter.mp hp).2 ▸ hp)
      rw [hS₃, Finset.prod_empty]; norm_num
  have h5_lt : ∏ p ∈ S₅, primeVarFactorQ p < 33 / 32 := by
    have h_lt := prod_primeVarFactorQ_lt_telescopeBarrierQ (J := 2) (le_refl 2) (S := S₅) fun p hp => by
      simp only [S₅, oddPrimeFactors, Finset.mem_filter, Nat.mem_primeFactors] at hp
      have hpr := hp.1.1.1; have hp2 := hp.1.2
      have hp5 : 5 ≤ p := by
        rcases lt_trichotomy p 3 with hlt | rfl | hgt
        · exact absurd (le_antisymm (Nat.lt_succ_iff.mp hlt) hpr.two_le) hp2
        · exact absurd rfl hp.2
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | h4
          · exact absurd (by norm_num : ¬ Nat.Prime 4) (fun h => h hpr)
          · exact h4
      exact ⟨hpr, hpr.mod_two_eq_one_iff_ne_two.mpr hp2, hp5⟩
    exact (by unfold telescopeBarrierQ; norm_num : telescopeBarrierQ 2 = 33 / 32) ▸ h_lt
  have h5_nonneg : 0 ≤ ∏ p ∈ S₅, primeVarFactorQ p := Finset.prod_nonneg fun p hp => by
    linarith [one_le_primeVarFactorQ (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.two_le]
  rw [hsplit]; nlinarith

private theorem coprime_prod_right_nat {W : ℕ} {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Coprime W p) :
    Nat.Coprime W (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (h p (Finset.mem_insert_self p s)).mul_right (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

private theorem primeFactors_prod_primes_nat {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpr := hS p (Finset.mem_insert_self p s)
    have hs_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q (Finset.mem_insert_of_mem hq)).ne_zero
    rw [Nat.primeFactors_mul hpr.ne_zero hs_ne, hpr.primeFactors,
      ih fun q hq => hS q (Finset.mem_insert_of_mem hq), Finset.insert_eq]

theorem exists_wheel_modVarianceFactorQ_tail_lt (ε : ℚ) (hε : 0 < ε) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ (W : ℕ) (S : Finset ℕ),
        (∀ p ∈ S, Nat.Prime p ∧ p % 2 = 1 ∧ 2 * J + 1 ≤ p) → 1 ≤ W → (∀ p ∈ S, ¬ p ∣ W) →
        modVarianceFactorQ (W * ∏ p ∈ S, p) < modVarianceFactorQ W * (1 + ε) ∧
        modVarianceFactorQ (W * ∏ p ∈ S, p) - modVarianceFactorQ W < ε := by
  let K : ℕ := 2 * ε.den + 2
  have hK2 : 2 ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK2, fun W S hS hW hnd => ?_⟩
  have hcop : Nat.Coprime W (∏ p ∈ S, p) := coprime_prod_right_nat fun p hp => ((hS p hp).1.coprime_iff_not_dvd.mpr (hnd p hp)).symm
  have hS_pos : 1 ≤ ∏ p ∈ S, p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero)
  have hprod_var : modVarianceFactorQ (W * ∏ p ∈ S, p) = modVarianceFactorQ W * ∏ p ∈ S, primeVarFactorQ p := by
    rw [modVarianceFactorQ_mul_of_coprime hW hS_pos hcop]; congr 1; unfold modVarianceFactorQ oddPrimeFactors
    rw [primeFactors_prod_primes_nat fun p hp => (hS p hp).1, Finset.filter_true_of_mem fun p hp => by have := (hS p hp).2.2; linarith]
  have htb_bound : telescopeBarrierQ K < 1 + ε / 2 := by
    unfold telescopeBarrierQ
    have hden_pos : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.pos
    have hnum_pos : 1 ≤ ε.num := Int.add_one_le_of_lt (by exact_mod_cast (div_pos_iff_of_pos_right hden_pos).mp (by rw [Rat.num_div_den]; exact hε : (0 : ℚ) < (ε.num : ℚ) / (ε.den : ℚ)) : (0 : ℤ) < ε.num)
    have h_inv_le : 1 / ε ≤ (ε.den : ℚ) := by
      have hsplit : 1 / ε = (ε.den : ℚ) / (ε.num : ℚ) := by conv_lhs => rw [← Rat.num_div_den ε, one_div_div]
      rw [hsplit]; exact div_le_self hden_pos.le (by exact_mod_cast hnum_pos)
    have hK_eq : (K : ℚ) = 2 * (ε.den : ℚ) + 2 := by dsimp only [K]; push_cast; rfl
    have hK2Q : (2 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK2
    have hden_tb : 0 < 16 * (K : ℚ) * ((K : ℚ) - 1) := by nlinarith
    have hK_gt2 : 2 / ε < (K : ℚ) := by
      have hmul : 2 / ε = 2 * (1 / ε) := by ring
      linarith
    have h_gt : 2 / ε < 16 * (K : ℚ) * ((K : ℚ) - 1) := by nlinarith
    have h1 : 1 / (16 * (K : ℚ) * ((K : ℚ) - 1)) < ε / 2 := by
      rw [div_lt_div_iff₀ hden_tb zero_lt_two]; have := mul_lt_mul_of_pos_right h_gt hε; rw [div_mul_cancel₀ _ (ne_of_gt hε)] at this; linarith
    linarith
  have hW_pos : 0 < modVarianceFactorQ W := Finset.prod_pos fun p hp =>
    lt_of_lt_of_le zero_lt_one (one_le_primeVarFactorQ (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le)
  have hW_le2 := modVarianceFactorQ_le_two W
  have hmul1 : modVarianceFactorQ (W * ∏ p ∈ S, p) < modVarianceFactorQ W * (1 + ε / 2) := by
    rw [hprod_var]; exact mul_lt_mul_of_pos_left (lt_trans (prod_primeVarFactorQ_lt_telescopeBarrierQ hK2 hS) htb_bound) hW_pos
  refine ⟨lt_trans hmul1 (mul_lt_mul_of_pos_left (by linarith) hW_pos), ?_⟩
  rw [hprod_var]; nlinarith

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachVarianceStabilization
