module

public import RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
public import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
public import RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
public import Operations.ReciprocityRules.ComplexReciprocalRules
public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (lcmAnchorNat)

@[expose] public section

/-!
# `GRH43b` — All-`k` Power-Absorber Euler Decoupling, Log-Free `R_χ × lcmAnchor` Ratio & `#085`/`GRH32` Bridge (Option 5)

Eliminates logarithmic estimates and `k = 2`-only restrictions by uniting:
1. **Unique All-`k` Power-Absorber Factorization (`k ≥ 1`, `GRH43b.1`):**
   Every `n ≥ 1` splits uniquely as `n = kFreePart k n * (kRootPart k n) ^ k` with
   `isKPowerFree k (kFreePart k n)`, specializing at `k = 2` directly onto `#024`
   `fromSquareAbsorberPair` / `toSquareAbsorberPair`.
2. **Log-Free All-`k` Euler Reconstitution (`∀ k ≥ 1`, `GRH43b.2`):**
   In any `CommRing R`, `(1 - z) * inv1 = 1` and `(1 - z^k) * invK = 1` imply
   `(∑ j ∈ Finset.range k, z^j) * invK = inv1`.
3. **All-`k` Power-Absorber Euler Decoupling on `Re(s) > 1` (`GRH43b.3`):**
   For every completely multiplicative bounded `w : ℕ → ℂ`, `k ≥ 1`, and `1 < s.re`,
   `LSeries (k-free w) s * LSeries (b ↦ w(b^k)) (k * s) = LSeries w s`, specializing to both
   `ζ(s) = L_{k-free}(s) * ζ(ks)` and `L(s, χ) = L_{k-free}(s, χ) * L(ks, χ^k)`.
4. **Pure-`ℚ` `R_χ × lcmAnchor` `GRH8` Bridge (`GRH43b.4`):**
   Proves `∏_{n ∈ ppFinset B} n.minFac = lcmAnchor B`, separates even-depth pure-square
   components (`lcmAnchor (Nat.sqrt B)`) from odd-depth components (`primorialAnchor B *
   oddGeThreePowAnchor B`), and establishes exact `(num R_χ) * (den R_χ) = lcmAnchor B`
   with pure inert exactness `R_χ = lcm(⌊√B⌋) / (P_B# · odd_{≥3}(B))`.
5. **`#085` `k`-Root Circle Switch & `GRH32` Hemisphere Widening (`GRH43b.5`):**
   Couples `kRootTowerGridLift_maps_to_evenRoot_line` (`Re(s) = 1/(2k)` for all `k ≥ 1`,
   landing on the critical line `Re(s) = 1/2` at `k = 1`) with
   `deuring_heilbronn_window_hemisphere_widening`.
-/

-- ============================================================================
-- SECTION 1 (`GRH43b.1`): ALL-`k` POWER-ABSORBER FACTORIZATION (`k ≥ 1`)
-- ============================================================================

/-- `n ≥ 1` is `k`-power-free (`isKPowerFree k n`) if no prime `k`-th power `p^k` divides `n`. -/
def isKPowerFree (k n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ p : ℕ, Nat.Prime p → ¬ (p ^ k ∣ n)

/-- Canonical `k`-free core part `∏_{p ∣ n} p ^ (v_p(n) % k)`. -/
noncomputable def kFreePart (k n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p % k)

/-- Canonical `k`-root absorber part `∏_{p ∣ n} p ^ (v_p(n) / k)`. -/
noncomputable def kRootPart (k n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p / k)

private lemma factorization_prod_pow_primeFactors {s : Finset ℕ} {e : ℕ → ℕ}
    (hs : ∀ q ∈ s, Nat.Prime q) {p : ℕ} (_hp : Nat.Prime p) :
    (∏ q ∈ s, q ^ e q).factorization p = if p ∈ s then e p else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hrs ih =>
    have hr : Nat.Prime r := hs r (Finset.mem_insert_self r s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q ^ e q) ≠ 0 :=
      (Finset.prod_pos fun q hq => pow_pos (hs' q hq).pos _).ne'
    rw [Finset.prod_insert hrs, Nat.factorization_mul (pow_pos hr.pos _).ne' hprod_ne,
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow hr, ih hs']
    by_cases hpr : p = r
    · subst hpr
      simp only [Finset.mem_insert_self, ↓reduceIte, hrs, Finsupp.single_eq_same, add_zero]
    · simp only [Finset.mem_insert, hpr, false_or]
      rw [Finsupp.single_eq_of_ne hpr, zero_add]

/-- **All-`k` Unique Power-Absorber Factorization (`k ≥ 1`) & `#024` Square Compatibility:**
    For every `k ≥ 1` and `n ≥ 1`:
    1. `kFreePart k n * (kRootPart k n) ^ k = n`;
    2. `isKPowerFree k (kFreePart k n)` (`1 ≤ kFreePart k n`, `1 ≤ kRootPart k n`);
    3. Uniqueness: any `(a, b)` with `isKPowerFree k a` and `a * b ^ k = n` satisfies `a = kFreePart k n` and `b = kRootPart k n`;
    4. At `k = 2`, `(fromSquareAbsorberPair (kFreePart 2 n) (kRootPart 2 n))` round-trips cleanly. -/
theorem allK_powerAbsorber_unique_factorization {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    kFreePart k n * (kRootPart k n) ^ k = n ∧
    isKPowerFree k (kFreePart k n) ∧
    1 ≤ kRootPart k n ∧
    (∀ a b : ℕ, isKPowerFree k a → a * b ^ k = n → a = kFreePart k n ∧ b = kRootPart k n) ∧
    (let p3 := fromSquareAbsorberPair (kFreePart 2 n) (kRootPart 2 n);
      toSquareAbsorberPair p3.1 p3.2.1 p3.2.2 = (kFreePart 2 n, kRootPart 2 n)) := by
  have hn0 : n ≠ 0 := by lia
  have hs_pr : ∀ p ∈ n.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hfree_pos : 1 ≤ kFreePart k n := by
    unfold kFreePart; simp only [hn0, ↓reduceIte]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => pow_pos (hs_pr p hp).pos _)
  have hroot_pos : 1 ≤ kRootPart k n := by
    unfold kRootPart; simp only [hn0, ↓reduceIte]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => pow_pos (hs_pr p hp).pos _)
  have hmul : kFreePart k n * (kRootPart k n) ^ k = n := by
    unfold kFreePart kRootPart
    simp only [hn0, ↓reduceIte, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hcongr : (∏ p ∈ n.primeFactors, p ^ (n.factorization p % k) * (p ^ (n.factorization p / k)) ^ k) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add, mul_comm (n.factorization p / k) k, Nat.mod_add_div]
    rw [hcongr]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hfree : isKPowerFree k (kFreePart k n) := by
    refine ⟨hfree_pos, fun p hp hpk => ?_⟩
    have h1 : k ≤ (kFreePart k n).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by lia : kFreePart k n ≠ 0)).mp hpk
    have hfac : (kFreePart k n).factorization p =
        if p ∈ n.primeFactors then n.factorization p % k else 0 := by
      unfold kFreePart; simp only [hn0, ↓reduceIte]
      exact factorization_prod_pow_primeFactors hs_pr hp
    rw [hfac] at h1
    by_cases hmem : p ∈ n.primeFactors
    · simp only [hmem, ↓reduceIte] at h1
      have hlt : n.factorization p % k < k := Nat.mod_lt _ (by lia)
      lia
    · simp only [hmem, ↓reduceIte] at h1; lia
  have huniq : ∀ a b : ℕ, isKPowerFree k a → a * b ^ k = n → a = kFreePart k n ∧ b = kRootPart k n := by
    intro a b ⟨ha1, ha_free⟩ hab
    have ha0 : a ≠ 0 := by lia
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, zero_pow (by lia), mul_zero] at hab
      lia
    have hfac_eq : ∀ p : ℕ, Nat.Prime p →
        a.factorization p = n.factorization p % k ∧ b.factorization p = n.factorization p / k := by
      intro p hp
      have hnp : n.factorization p = a.factorization p + k * b.factorization p := by
        rw [← hab, Nat.factorization_mul ha0 (pow_ne_zero k hb0), Nat.factorization_pow]
        simp
      have halt : a.factorization p < k := by
        by_contra hge
        exact ha_free p hp ((hp.pow_dvd_iff_le_factorization ha0).mpr (by lia))
      have hdiv : (a.factorization p + k * b.factorization p) / k = b.factorization p := by
        rw [Nat.add_mul_div_left _ _ (by lia), Nat.div_eq_of_lt halt, zero_add]
      have hmod : (a.factorization p + k * b.factorization p) % k = a.factorization p := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt halt]
      exact ⟨by rw [hnp, hmod], by rw [hnp, hdiv]⟩
    have ha_eq : a = kFreePart k n := by
      apply Nat.eq_of_factorization_eq ha0 (by lia : kFreePart k n ≠ 0)
      intro p
      by_cases hp : Nat.Prime p
      · have hf : (kFreePart k n).factorization p =
            if p ∈ n.primeFactors then n.factorization p % k else 0 := by
          unfold kFreePart; simp only [hn0, ↓reduceIte]
          exact factorization_prod_pow_primeFactors hs_pr hp
        rw [hf, (hfac_eq p hp).1]
        by_cases hmem : p ∈ n.primeFactors
        · simp [hmem]
        · have hnp0 : n.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd => hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩)
          simp [hmem, hnp0]
      · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime (kFreePart k n) hp]
    have hb_eq : b = kRootPart k n := by
      apply Nat.eq_of_factorization_eq hb0 (by lia : kRootPart k n ≠ 0)
      intro p
      by_cases hp : Nat.Prime p
      · have hf : (kRootPart k n).factorization p =
            if p ∈ n.primeFactors then n.factorization p / k else 0 := by
          unfold kRootPart; simp only [hn0, ↓reduceIte]
          exact factorization_prod_pow_primeFactors hs_pr hp
        rw [hf, (hfac_eq p hp).2]
        by_cases hmem : p ∈ n.primeFactors
        · simp [hmem]
        · have hnp0 : n.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd => hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩)
          simp [hmem, hnp0]
      · rw [Nat.factorization_eq_zero_of_not_prime b hp, Nat.factorization_eq_zero_of_not_prime (kRootPart k n) hp]
    exact ⟨ha_eq, hb_eq⟩
  have hround :
      (let p3 := fromSquareAbsorberPair (kFreePart 2 n) (kRootPart 2 n);
       toSquareAbsorberPair p3.1 p3.2.1 p3.2.2 = (kFreePart 2 n, kRootPart 2 n)) := by
    dsimp only; unfold fromSquareAbsorberPair toSquareAbsorberPair
    exact Prod.ext
      (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _))
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
  exact ⟨hmul, hfree, hroot_pos, huniq, hround⟩

-- ============================================================================
-- SECTION 2 (`GRH43b.2–43b.3`): LOG-FREE ALL-`k` EULER RECONSTITUTION & `LSeries`
-- ============================================================================

/-- **Log-Free All-`k` Algebraic Euler Reconstitution (`∀ k ≥ 1`):**
    In any `CommRing R`, `(1 - z) * inv1 = 1` and `(1 - z^k) * invK = 1` imply
    `(∑ j ∈ Finset.range k, z^j) * invK = inv1`. Generalizes `eft_logFree_euler_reconstitution` (`k = 2`). -/
theorem eft_allK_logFree_euler_reconstitution {R : Type*} [CommRing R] (k : ℕ)
    (z inv1 invK : R) (h1 : (1 - z) * inv1 = 1) (hk : (1 - z ^ k) * invK = 1) :
    (∑ j ∈ Finset.range k, z ^ j) * invK = inv1 := by
  have hfact : (1 - z) * (∑ j ∈ Finset.range k, z ^ j) = 1 - z ^ k := by
    rw [mul_comm, geom_sum_mul_neg z k]
  calc (∑ j ∈ Finset.range k, z ^ j) * invK
      = inv1 * (1 - z) * (∑ j ∈ Finset.range k, z ^ j) * invK := by
        rw [mul_comm inv1 (1 - z), h1, one_mul]
    _ = inv1 * (((1 - z) * (∑ j ∈ Finset.range k, z ^ j)) * invK) := by ring
    _ = inv1 * ((1 - z ^ k) * invK) := by rw [hfact]
    _ = inv1 := by rw [hk, mul_one]

/-- Helper mask for `k`-th powers: `isKthPower k m` holds iff `1 ≤ m` and `∃ b, m = b^k`. -/
def isKthPower (k m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ b : ℕ, m = b ^ k

private lemma kFree_conv_kPow_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (w : ℕ → ℂ) (hw_mul : ∀ a b : ℕ, w (a * b) = w a * w b) :
    LSeries.convolution
        (fun a => if isKPowerFree k a then w a else 0)
        (fun m => if isKthPower k m then w m else 0) n = w n := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => (if isKPowerFree k a then w a else 0) * (if isKthPower k b then w b else 0))]
  obtain ⟨hmul, hfree, hroot_pos, huniq, _⟩ := allK_powerAbsorber_unique_factorization hk hn
  have ha0 : kFreePart k n ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨⟨(kRootPart k n) ^ k, hmul.symm⟩, by lia⟩
  rw [Finset.sum_eq_single (kFreePart k n)]
  · have hdiv_eq : n / kFreePart k n = (kRootPart k n) ^ k :=
      Nat.div_eq_of_eq_mul_right hfree.1 hmul.symm
    have hpow_pred : isKthPower k (n / kFreePart k n) := by
      rw [hdiv_eq]
      exact ⟨Nat.one_le_pow k _ hroot_pos, kRootPart k n, rfl⟩
    simp only [hfree, hpow_pred, ↓reduceIte]
    rw [← hw_mul, hdiv_eq, hmul]
  · intro a ha hne
    by_cases hfa : isKPowerFree k a
    · by_cases hpa : isKthPower k (n / a)
      · obtain ⟨_, b, hb⟩ := hpa
        have hdiv : a ∣ n := (Nat.mem_divisors.mp ha).1
        have hab : a * b ^ k = n := by rw [← hb]; exact Nat.mul_div_cancel' hdiv
        exact absurd (huniq a b hfa hab).1 hne
      · simp [hfa, hpa]
    · simp [hfa]
  · intro hnot; exact absurd ha0 hnot

private lemma lSeriesSummable_of_norm_le_one (f : ℕ → ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s := by
  have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  unfold LSeriesSummable at h1 ⊢
  refine h1.norm.of_norm_bounded fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [LSeries.term]
  · have hn0 : n ≠ 0 := hn1.ne'
    simp only [LSeries.term, hn0, ↓reduceIte, Pi.one_apply, norm_div, norm_one]
    exact div_le_div_of_nonneg_right (hf n) (norm_nonneg _)

private lemma nat_pow_cpow_eq {b : ℕ} (hb : 1 ≤ b) (k : ℕ) (s : ℂ) :
    ((b ^ k : ℕ) : ℂ) ^ s = (b : ℂ) ^ ((k : ℂ) * s) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hb0 : b ≠ 0 := by lia
    have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have hrew : ((b ^ (m + 1) : ℕ) : ℂ) = (((b : ℝ) : ℂ) * ((b ^ m : ℕ) : ℂ)) := by
      rw [pow_succ']; push_cast; rfl
    rw [hrew, Complex.ofReal_mul_cpow (Nat.cast_nonneg b) _ s, Complex.ofReal_natCast, ih,
      ← Complex.cpow_add _ _ hbC, Nat.cast_add, Nat.cast_one]
    congr 1; ring

private lemma dirichletChar_pow_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {k : ℕ} (hk : 1 ≤ k) (x : ZMod N) : (χ ^ k) x = (χ x) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by lia⟩
  induction m with
  | zero => simp
  | succ r ih =>
    calc (χ ^ (r + 1 + 1)) x = (χ ^ (r + 1) * χ) x := by rw [pow_succ]
      _ = (χ ^ (r + 1)) x * χ x := MulChar.mul_apply _ _ _
      _ = χ x ^ (r + 1) * χ x := by rw [ih (by lia)]
      _ = χ x ^ (r + 1 + 1) := (pow_succ _ _).symm

/-- **All-`k` Power-Absorber Euler Decoupling on `Re(s) > 1` (`GRH43b.3`):**
    For EVERY `k ≥ 1`, every completely multiplicative `w : ℕ → ℂ` with `‖w n‖ ≤ 1`, and ALL `1 < s.re`:
    1. `LSeries (k-free w) s * LSeries (b ↦ w (b ^ k)) (k * s) = LSeries w s`;
    2. **Zeta Specialization (`w = 1`):** `L_{k-free}(s) * ζ(k s) = ζ(s)`;
    3. **Dirichlet `L`-Specialization (`w = χ`):** `L_{k-free}(s, χ) * L(k s, χ ^ k) = L(s, χ)`. -/
theorem allK_powerAbsorber_euler_decoupling_on_re_gt_one {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    (∀ (w : ℕ → ℂ), (∀ a b : ℕ, w (a * b) = w a * w b) → (∀ n : ℕ, ‖w n‖ ≤ 1) →
      LSeriesSummable (fun n => if isKPowerFree k n then w n else 0) s ∧
      LSeriesSummable (fun b => w (b ^ k)) ((k : ℂ) * s) ∧
      LSeries (fun n => if isKPowerFree k n then w n else 0) s *
        LSeries (fun b => w (b ^ k)) ((k : ℂ) * s) = LSeries w s) ∧
    (LSeries (fun n => if isKPowerFree k n then (1 : ℂ) else 0) s * riemannZeta ((k : ℂ) * s) =
      riemannZeta s) ∧
    (∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      LSeries (fun n => if isKPowerFree k n then χ (n : ZMod N) else 0) s *
        DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) =
      DirichletCharacter.LFunction χ s) := by
  have hks : 1 < ((k : ℂ) * s).re := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    nlinarith
  have hgen : ∀ (w : ℕ → ℂ), (∀ a b : ℕ, w (a * b) = w a * w b) → (∀ n : ℕ, ‖w n‖ ≤ 1) →
      LSeriesSummable (fun n => if isKPowerFree k n then w n else 0) s ∧
      LSeriesSummable (fun b => w (b ^ k)) ((k : ℂ) * s) ∧
      LSeries (fun n => if isKPowerFree k n then w n else 0) s *
        LSeries (fun b => w (b ^ k)) ((k : ℂ) * s) = LSeries w s := by
    intro w hw_mul hw_bd
    let fFree : ℕ → ℂ := fun n => if isKPowerFree k n then w n else 0
    let gPow : ℕ → ℂ := fun m => if isKthPower k m then w m else 0
    have hf_sum : LSeriesSummable fFree s := lSeriesSummable_of_norm_le_one fFree (fun n => by
      dsimp only [fFree]; split_ifs <;> simp [hw_bd n]) hs
    have hg_sum : LSeriesSummable gPow s := lSeriesSummable_of_norm_le_one gPow (fun m => by
      dsimp only [gPow]; split_ifs <;> simp [hw_bd m]) hs
    have hbk_sum : LSeriesSummable (fun b => w (b ^ k)) ((k : ℂ) * s) :=
      lSeriesSummable_of_norm_le_one _ (fun b => hw_bd (b ^ k)) hks
    have hinj : Function.Injective (fun b : ℕ => b ^ k) := fun b₁ b₂ h =>
      Nat.pow_left_injective (by lia) h
    have hterm_pow : ∀ b : ℕ, LSeries.term gPow s (b ^ k) =
        LSeries.term (fun b => w (b ^ k)) ((k : ℂ) * s) b := fun b => by
      rcases Nat.eq_zero_or_pos b with rfl | hb1
      · have h0k : (0 : ℕ) ^ k = 0 := zero_pow (by lia)
        simp [LSeries.term, h0k]
      · have hb0 : b ≠ 0 := hb1.ne'
        have hbk0 : b ^ k ≠ 0 := pow_ne_zero k hb0
        have hp_pred : isKthPower k (b ^ k) := ⟨Nat.succ_le_of_lt (pow_pos hb1 k), b, rfl⟩
        simp only [LSeries.term, hb0, hbk0, ↓reduceIte, gPow, hp_pred]
        rw [nat_pow_cpow_eq hb1 k s]
    have hzero_nonk : ∀ m : ℕ, m ∉ Set.range (fun b : ℕ => b ^ k) → LSeries.term gPow s m = 0 := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp [LSeries.term]
      · have hnk : ¬ isKthPower k m := by
          rintro ⟨_, b, hb⟩
          exact hm ⟨b, hb.symm⟩
        simp [LSeries.term, hm1.ne', gPow, hnk]
    have hg_eq : LSeries gPow s = LSeries (fun b => w (b ^ k)) ((k : ℂ) * s) := by
      unfold LSeries
      have hsupp : Function.support (LSeries.term gPow s) ⊆ Set.range (fun b : ℕ => b ^ k) :=
        fun m hm => by_contra fun hmr => hm (hzero_nonk m hmr)
      rw [← Function.Injective.tsum_eq hinj hsupp]
      exact tsum_congr hterm_pow
    have hconv_eq : LSeries (LSeries.convolution fFree gPow) s = LSeries w s := by
      unfold LSeries
      refine tsum_congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp [LSeries.term]
      · simp only [LSeries.term, hn1.ne', ↓reduceIte]
        rw [kFree_conv_kPow_eq hk hn1 w hw_mul]
    refine ⟨hf_sum, hbk_sum, ?_⟩
    rw [← hg_eq, ← LSeries_convolution' hf_sum hg_sum, hconv_eq]
  have hzeta : LSeries (fun n => if isKPowerFree k n then (1 : ℂ) else 0) s * riemannZeta ((k : ℂ) * s) =
      riemannZeta s := by
    have h := (hgen (fun _ => (1 : ℂ)) (fun _ _ => by ring) (fun _ => by simp)).2.2
    rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_one_eq_riemannZeta hks]
    simpa [Pi.one_def] using h
  refine ⟨hgen, hzeta, fun {N} _ χ => ?_⟩
  have h := (hgen (fun n => χ (n : ZMod N)) (fun a b => by push_cast; exact map_mul χ _ _)
    (fun n => χ.norm_le_one _)).2.2
  have hLk : LSeries (fun b => χ ((b ^ k : ℕ) : ZMod N)) ((k : ℂ) * s) =
      DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries (χ ^ k) hks]
    unfold LSeries
    refine tsum_congr fun b => ?_
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · simp [LSeries.term]
    · simp only [LSeries.term, hb1.ne', ↓reduceIte]
      have hch : χ ((b ^ k : ℕ) : ZMod N) = (χ ^ k) (b : ZMod N) := by
        rw [Nat.cast_pow, map_pow, dirichletChar_pow_apply χ hk]
      rw [hch]
  rw [hLk, ← DirichletCharacter.LFunction_eq_LSeries χ hs] at h
  exact h

-- ============================================================================
-- SECTION 3 (`GRH43b.4`): PURE-`ℚ` `R_χ × lcmAnchor` `GRH8` RATIO BRIDGE
-- ============================================================================

/-- Finite prime-power carrier `[1, B] ∩ PrimePows` (`ppFinset B`). -/
noncomputable def ppFinset (B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter IsPrimePow

/-- Depth-1 odd-depth slice of `ppFinset B` (primes `≤ B`). -/
noncomputable def ppOddDepth1 (B : ℕ) : Finset ℕ :=
  (ppFinset B).filter Nat.Prime

/-- Even-depth pure-square slice of `ppFinset B` (`p^(2b) ≤ B`). -/
noncomputable def ppEvenDepth (B : ℕ) : Finset ℕ :=
  (ppFinset B).filter IsSquare

/-- Odd-depth `≥ 3` slice of `ppFinset B` (`p^(2b+1) ≤ B`, `b ≥ 1`). -/
noncomputable def ppOddDepthGe3 (B : ℕ) : Finset ℕ :=
  (ppFinset B).filter isOddPrimePowGeThree

private lemma isPrimePow_nat_elim {n : ℕ} (h : IsPrimePow n) :
    ∃ p e : ℕ, Nat.Prime p ∧ 1 ≤ e ∧ p ^ e = n := by
  rw [isPrimePow_nat_iff] at h
  obtain ⟨p, e, hp, he, hpe⟩ := h
  exact ⟨p, e, hp, he, hpe⟩

private lemma prime_pow_minFac_local {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).minFac = p := by
  have h1 : p ^ k ≠ 1 := by
    have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by lia) p)
    lia
  have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime h1
  exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))

private lemma primorialAnchor_pos_local (B : ℕ) : 0 < primorialAnchor B := by
  unfold primorialAnchor
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private lemma oddGeThreePowAnchor_pos_local (B : ℕ) : 0 < oddGeThreePowAnchor B := by
  unfold oddGeThreePowAnchor
  refine Finset.prod_pos fun n hn => ?_
  obtain ⟨p, k, hp, hk, _, rfl⟩ := (Finset.mem_filter.mp hn).2
  have h1 : 1 < p ^ k := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by lia) p)
  exact (Nat.minFac_prime (by lia)).pos

private lemma lcmAnchor_pos_local (B : ℕ) : 0 < lcmAnchor B := by
  induction B using Nat.strongRecOn with
  | _ B ih =>
    rcases lt_or_ge B 2 with hlt | hge
    · interval_cases B
      · simp [lcmAnchor, lcmAnchorNat]
      · simp [lcmAnchor, lcmAnchorNat]
    · have hsq_lt : Nat.sqrt B < B := Nat.sqrt_lt'.mpr (by nlinarith)
      rw [lcmAnchor_exact_grh8_multiplicative_folding B]
      exact Nat.mul_pos (Nat.mul_pos (primorialAnchor_pos_local B) (ih _ hsq_lt))
        (oddGeThreePowAnchor_pos_local B)

/-- **Exact `ppFinset` Prime-Power Anchor Theorem (`GRH43b.4a`):**
    1. `∏ n ∈ ppFinset B, n.minFac = lcmAnchor B` for EVERY `B : ℕ`;
    2. `∏ n ∈ ppOddDepth1 B, n.minFac = primorialAnchor B`;
    3. `∏ n ∈ ppEvenDepth B, n.minFac = lcmAnchor (Nat.sqrt B)`;
    4. `∏ n ∈ ppOddDepthGe3 B, n.minFac = oddGeThreePowAnchor B`;
    5. `ppFinset B = ppOddDepth1 B ∪ ppEvenDepth B ∪ ppOddDepthGe3 B`. -/
theorem ppFinset_lcmAnchor_and_grh8_partition (B : ℕ) :
    (∏ n ∈ ppFinset B, n.minFac) = lcmAnchor B ∧
    (∏ n ∈ ppOddDepth1 B, n.minFac) = primorialAnchor B ∧
    (∏ n ∈ ppEvenDepth B, n.minFac) = lcmAnchor (Nat.sqrt B) ∧
    (∏ n ∈ ppOddDepthGe3 B, n.minFac) = oddGeThreePowAnchor B ∧
    ppFinset B = ppOddDepth1 B ∪ ppEvenDepth B ∪ ppOddDepthGe3 B := by
  have hprod_lcm : ∀ M : ℕ, (∏ n ∈ ppFinset M, n.minFac) = lcmAnchor M := by
    intro M
    induction M with
    | zero =>
      simp [ppFinset, lcmAnchor, lcmAnchorNat]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · intro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.succ_pos m, le_rfl⟩
          · exact ⟨h1, Nat.le_succ_of_le h2⟩
      by_cases hpp : IsPrimePow (m + 1)
      · have hpp_eq : ppFinset (m + 1) = insert (m + 1) (ppFinset m) := by
          unfold ppFinset; rw [hIcc, Finset.filter_insert]; simp only [hpp, ↓reduceIte]
        have hnmem : m + 1 ∉ ppFinset m := fun hm => by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          lia
        obtain ⟨p, a, hp, ha_pos, hpow⟩ := isPrimePow_nat_elim hpp
        have hmin : (m + 1).minFac = p := hpow ▸ prime_pow_minFac_local hp ha_pos
        rw [hpp_eq, Finset.prod_insert hnmem, hmin, ih,
          f0342_lcmAnchor_prime_power_jump hp ha_pos hpow.symm]
      · have hpp_eq : ppFinset (m + 1) = ppFinset m := by
          unfold ppFinset; rw [hIcc, Finset.filter_insert]; simp only [hpp, ↓reduceIte]
        have hlog_eq : Real.log (lcmAnchor (m + 1) : ℝ) = Real.log (lcmAnchor m : ℝ) := by
          rw [log_lcmAnchor_eq_sum_vonMangoldt, log_lcmAnchor_eq_sum_vonMangoldt, hIcc, Finset.sum_insert (by simp)]
          have hvm : ArithmeticFunction.vonMangoldt (m + 1) = 0 := by
            simp [ArithmeticFunction.vonMangoldt_apply, hpp]
          rw [hvm, zero_add]
        have hlcm_eq : lcmAnchor (m + 1) = lcmAnchor m := by
          have hpos1 : (0 : ℝ) < (lcmAnchor (m + 1) : ℝ) := by exact_mod_cast lcmAnchor_pos_local (m + 1)
          have hpos0 : (0 : ℝ) < (lcmAnchor m : ℝ) := by exact_mod_cast lcmAnchor_pos_local m
          exact_mod_cast Real.log_injOn_pos hpos1 hpos0 hlog_eq
        rw [hpp_eq, ih, hlcm_eq]
  have h1 : (∏ n ∈ ppOddDepth1 B, n.minFac) = primorialAnchor B := by
    have hset : ppOddDepth1 B = (Finset.Icc 2 B).filter Nat.Prime := by
      ext p; simp only [ppOddDepth1, ppFinset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨_, hB⟩, _⟩, hp⟩ => ⟨⟨hp.two_le, hB⟩, hp⟩,
             fun ⟨⟨h2, hB⟩, hp⟩ => ⟨⟨⟨by lia, hB⟩, hp.isPrimePow⟩, hp⟩⟩
    rw [hset]; unfold primorialAnchor
    refine Finset.prod_congr rfl fun p hp => ?_
    exact (Finset.mem_filter.mp hp).2.minFac_eq
  have h2 : (∏ n ∈ ppEvenDepth B, n.minFac) = lcmAnchor (Nat.sqrt B) := by
    rw [← hprod_lcm (Nat.sqrt B)]
    refine (Finset.prod_bij (fun m _ => m ^ 2) ?_ ?_ ?_ ?_).symm
    · intro m hm
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hm_pp := (Finset.mem_filter.mp hm).2
      have hm2_le : m ^ 2 ≤ B := le_trans (Nat.pow_le_pow_left hm_icc.2 2) (by rw [sq]; exact Nat.sqrt_le B)
      have hm2_1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_icc.1
      obtain ⟨p, k, hp, hk1, hpk⟩ := isPrimePow_nat_elim hm_pp
      have hm2_pp : IsPrimePow (m ^ 2) := by
        rw [← hpk, ← pow_mul]
        exact hp.isPrimePow.pow (by lia)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm2_1, hm2_le⟩, hm2_pp⟩, ⟨m, sq m⟩⟩
    · intro m₁ _ m₂ _ heq
      exact Nat.pow_left_injective (by norm_num) heq
    · intro n hn
      have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hn_pp := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      obtain ⟨k, hsq⟩ := (Finset.mem_filter.mp hn).2
      have hn_eq : n = k ^ 2 := by rw [hsq, sq]
      obtain ⟨p, e, hp, he1, hpe⟩ := isPrimePow_nat_elim hn_pp
      have hn2 : 2 ≤ n := by rw [← hpe]; exact le_trans hp.two_le (Nat.le_self_pow (by lia) p)
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k ≤ 1 := by lia
        have : k ^ 2 ≤ 1 := Nat.pow_le_one_iff (by norm_num : 2 ≠ 0) |>.mpr hk1
        rw [← hn_eq] at this; lia
      have hk_le : k ≤ Nat.sqrt B := Nat.le_sqrt.mpr (by rw [← sq, ← hn_eq]; exact hn_icc.2)
      have hk0 : k ≠ 0 := by lia
      have hpf_eq : k.primeFactors = {p} := by
        apply Finset.Subset.antisymm
        · intro q hq
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
          have hqpe : q ∣ p ^ e := by rw [hpe, hn_eq, sq]; exact dvd_mul_of_dvd_left hqk k
          rw [Finset.mem_singleton]
          exact (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow hqpe)
        · rw [Finset.singleton_subset_iff]
          have hpm : p ∣ k := by
            have hdpe : k.minFac ∣ p ^ e := by
              rw [hpe, hn_eq, sq]
              exact dvd_mul_of_dvd_left (Nat.minFac_dvd k) k
            have hmp : k.minFac.Prime := Nat.minFac_prime (by lia)
            have heq := (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow hdpe)
            rw [← heq]; exact Nat.minFac_dvd k
          exact Nat.mem_primeFactors.mpr ⟨hp, hpm, hk0⟩
      have hk_pow : p ^ (k.factorization p) = k := by
        have hself := Nat.prod_factorization_pow_eq_self hk0
        rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hself
        exact hself
      have hkf1 : 1 ≤ k.factorization p := by
        by_contra h0
        have heq0 : k.factorization p = 0 := by lia
        rw [heq0, pow_zero] at hk_pow
        lia
      have hk_pp : IsPrimePow k := hk_pow ▸ hp.isPrimePow.pow (by lia)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, hk_le⟩, hk_pp⟩, hn_eq.symm⟩
    · intro m hm
      obtain ⟨p, k, hp, hk1, hpk⟩ := isPrimePow_nat_elim (Finset.mem_filter.mp hm).2
      rw [← hpk, ← pow_mul, prime_pow_minFac_local hp hk1, prime_pow_minFac_local hp (by lia)]
  have h3 : (∏ n ∈ ppOddDepthGe3 B, n.minFac) = oddGeThreePowAnchor B := by
    have hset : ppOddDepthGe3 B = (Finset.Icc 1 B).filter isOddPrimePowGeThree := by
      ext n; simp only [ppOddDepthGe3, ppFinset, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hI, _⟩, hO⟩ => ⟨hI, hO⟩, fun ⟨hI, hO⟩ => ⟨⟨hI, ?_⟩, hO⟩⟩
      obtain ⟨p, k, hp, hk, _, rfl⟩ := hO
      exact hp.isPrimePow.pow (by lia)
    rw [hset]; rfl
  have hpart : ppFinset B = ppOddDepth1 B ∪ ppEvenDepth B ∪ ppOddDepthGe3 B := by
    ext n; simp only [Finset.mem_union, ppOddDepth1, ppEvenDepth, ppOddDepthGe3, Finset.mem_filter]
    constructor
    · intro hn
      obtain ⟨p, k, hp, hk1, hpk⟩ := isPrimePow_nat_elim (Finset.mem_filter.mp hn).2
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · left; left; have hpn : p = n := by simpa using hpk
        exact ⟨hn, hpn ▸ hp⟩
      · rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
        · left; right; exact ⟨hn, ⟨p ^ a, by rw [← hpk, ha, pow_add]⟩⟩
        · right; exact ⟨hn, p, 2 * a + 1, hp, by lia, by lia, by rw [← hpk, ha]⟩
    · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
  exact ⟨hprod_lcm B, h1, h2, h3, hpart⟩

private lemma prod_filter_split_mul_eq {α β : Type*} [CommMonoid β] (S : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hpart : ∀ a ∈ S, P a ↔ ¬ Q a) (f : α → β) :
    (∏ a ∈ S.filter P, f a) * (∏ a ∈ S.filter Q, f a) = ∏ a ∈ S, f a := by
  have hdisj : Disjoint (S.filter P) (S.filter Q) := Finset.disjoint_filter.mpr fun a ha hPa hQa =>
    (hpart a ha).mp hPa hQa
  have hunion : S.filter P ∪ S.filter Q = S := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      by_cases hQa : Q a
      · exact Or.inr ⟨ha, hQa⟩
      · exact Or.inl ⟨ha, (hpart a ha).mpr hQa⟩
  rw [← Finset.prod_union hdisj, hunion]

/-- **Pure-`ℚ` `R_χ × lcmAnchor` `GRH8` Law (`GRH43b.4b`):**
    1. Whenever `χ` is completely multiplicative on primes `≤ B` with `χ(p) ∈ {1, -1}` (every quadratic
       character coprime to all primes `≤ B`), every even-depth prime power `p^(2b)` contributes to the
       numerator (`χ(p^(2b)) = +1`) and `(num R_χ) * (den R_χ) = lcmAnchor B`!
    2. When all primes `≤ B` are inert (`χ(p) = -1`), `R_χ` collapses with zero slack to
       `lcmAnchor (Nat.sqrt B) / (primorialAnchor B * oddGeThreePowAnchor B)`. -/
theorem rationalFlickerCharRatio_ppFinset_lcmAnchor_law (B : ℕ) (χ : ℕ → ℤ)
    (hmul : ∀ a b : ℕ, χ (a * b) = χ a * χ b)
    (hpm : ∀ p : ℕ, Nat.Prime p → p ≤ B → χ p = 1 ∨ χ p = -1) :
    (∏ n ∈ (ppFinset B).filter (fun n => χ n = 1), (n.minFac : ℚ)) *
        (∏ n ∈ (ppFinset B).filter (fun n => χ n = -1), (n.minFac : ℚ)) =
      (lcmAnchor B : ℚ) ∧
    ((∀ p : ℕ, Nat.Prime p → p ≤ B → χ p = -1) →
      rationalFlickerCharRatio (ppFinset B) (fun n => (n.minFac : ℚ)) χ =
        (lcmAnchor (Nat.sqrt B) : ℚ) /
          ((primorialAnchor B : ℚ) * (oddGeThreePowAnchor B : ℚ))) := by
  have hpow_χ : ∀ p e : ℕ, 1 ≤ e → χ (p ^ e) = (χ p) ^ e := by
    intro p e he
    induction e with
    | zero => lia
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp
      · rw [pow_succ, pow_succ, hmul, ih hm1]
  have hpm_pp : ∀ n ∈ ppFinset B, χ n = 1 ∨ χ n = -1 := by
    intro n hn
    have hnB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    obtain ⟨p, e, hp, he1, hpe⟩ := isPrimePow_nat_elim (Finset.mem_filter.mp hn).2
    have hpB : p ≤ B := le_trans (by rw [← hpe]; exact Nat.le_self_pow (by lia) p) hnB
    rw [← hpe, hpow_χ p e he1]
    rcases hpm p hp hpB with h1 | hm1
    · left; rw [h1, one_pow]
    · rw [hm1]
      rcases Nat.even_or_odd e with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · left; rw [show a + a = 2 * a by ring, pow_mul, neg_one_sq, one_pow]
      · right; rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
  have hprod_eq : (∏ n ∈ ppFinset B, (n.minFac : ℚ)) = (lcmAnchor B : ℚ) := by
    have hnat := (ppFinset_lcmAnchor_and_grh8_partition B).1
    have hq : (∏ n ∈ ppFinset B, (n.minFac : ℚ)) = ((∏ n ∈ ppFinset B, n.minFac : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hq, hnat]
  have hsplit :
      (∏ n ∈ (ppFinset B).filter (fun n => χ n = 1), (n.minFac : ℚ)) *
          (∏ n ∈ (ppFinset B).filter (fun n => χ n = -1), (n.minFac : ℚ)) =
        (lcmAnchor B : ℚ) := by
    rw [← hprod_eq]
    refine prod_filter_split_mul_eq (ppFinset B) (fun n => χ n = 1) (fun n => χ n = -1) ?_ _
    intro n hn
    constructor
    · intro h1 hm1; rw [h1] at hm1; norm_num at hm1
    · intro hne; exact (hpm_pp n hn).resolve_right hne
  refine ⟨hsplit, fun hall_inert => ?_⟩
  unfold rationalFlickerCharRatio
  have hnum_set : (ppFinset B).filter (fun n => χ n = 1) = ppEvenDepth B := by
    ext n; simp only [Finset.mem_filter, ppEvenDepth]
    constructor
    · rintro ⟨hn, h1⟩
      refine ⟨hn, ?_⟩
      have hnB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      obtain ⟨p, e, hp, he1, hpe⟩ := isPrimePow_nat_elim (Finset.mem_filter.mp hn).2
      have hpB : p ≤ B := le_trans (by rw [← hpe]; exact Nat.le_self_pow (by lia) p) hnB
      have hmi : χ p = -1 := hall_inert p hp hpB
      rw [← hpe, hpow_χ p e he1, hmi] at h1
      rcases Nat.even_or_odd e with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨p ^ a, by rw [← hpe, pow_add]⟩
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at h1
        norm_num at h1
    · rintro ⟨hn, k, hk⟩
      refine ⟨hn, ?_⟩
      obtain ⟨p, e, hp, he1, hpe⟩ := isPrimePow_nat_elim (Finset.mem_filter.mp hn).2
      have hnB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hpB : p ≤ B := le_trans (by rw [← hpe]; exact Nat.le_self_pow (by lia) p) hnB
      have hmi : χ p = -1 := hall_inert p hp hpB
      have hev : Even e := by
        by_contra hodd
        obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hodd
        have hvp : (p ^ e).factorization p = (k * k).factorization p := by rw [hpe, hk]
        have hk0 : k ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hk
          have : 0 < p ^ e := pow_pos hp.pos e
          lia
        rw [hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_mul hk0 hk0] at hvp
        have h2d : 2 ∣ e := by rw [hvp]; exact ⟨k.factorization p, by simp; ring⟩
        lia
      obtain ⟨a, rfl⟩ := hev
      rw [← hpe, hpow_χ p (a + a) he1, hmi, show a + a = 2 * a by ring, pow_mul, neg_one_sq, one_pow]
  have hden_set : (ppFinset B).filter (fun n => χ n = -1) = ppOddDepth1 B ∪ ppOddDepthGe3 B := by
    ext n; simp only [Finset.mem_filter, Finset.mem_union, ppOddDepth1, ppOddDepthGe3]
    constructor
    · rintro ⟨hn, hm1⟩
      obtain ⟨p, e, hp, he1, hpe⟩ := isPrimePow_nat_elim (Finset.mem_filter.mp hn).2
      rcases eq_or_lt_of_le he1 with rfl | he2
      · left
        have hpn : p = n := by simpa using hpe
        exact ⟨hn, hpn ▸ hp⟩
      · right
        have he_odd : e % 2 = 1 := by
          by_contra hnot
          have hev : e = 2 * (e / 2) := by lia
          have hnB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
          have hpB : p ≤ B := le_trans (by rw [← hpe]; exact Nat.le_self_pow (by lia) p) hnB
          rw [← hpe, hev, hpow_χ p (2 * (e / 2)) (by lia), hall_inert p hp hpB,
            pow_mul, neg_one_sq, one_pow] at hm1
          norm_num at hm1
        exact ⟨hn, p, e, hp, by lia, he_odd, hpe.symm⟩
    · rintro (⟨hn, hp⟩ | ⟨hn, p, e, hp, he2, hodd, rfl⟩)
      · exact ⟨hn, hall_inert n hp (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
      · have hnB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hpB : p ≤ B := le_trans (Nat.le_self_pow (by lia) p) hnB
        have he_eq : e = 2 * (e / 2) + 1 := by lia
        have hch : χ (p ^ e) = -1 := by
          rw [he_eq, hpow_χ p (2 * (e / 2) + 1) (by lia), hall_inert p hp hpB,
            pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        exact ⟨hn, hch⟩
  have hdisj_odd : Disjoint (ppOddDepth1 B) (ppOddDepthGe3 B) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn3
    have hp : Nat.Prime n := (Finset.mem_filter.mp hn1).2
    obtain ⟨p, e, hp', he2, _, hpe⟩ := (Finset.mem_filter.mp hn3).2
    rw [hpe] at hp
    have hnot : ¬ Nat.Prime (p ^ e) := fun h => by
      rcases Nat.Prime.eq_one_or_self_of_dvd h p (dvd_trans (dvd_refl p) (dvd_pow_self p (by lia))) with h1 | hself
      · exact hp'.ne_one h1
      · have hp3 : p < p ^ 3 := by
          rw [show p ^ 3 = p * p * p by ring]
          nlinarith [hp'.two_le]
        have h3e : p ^ 3 ≤ p ^ e := Nat.pow_le_pow_right hp'.pos he2
        rw [← hself] at h3e
        linarith
    exact hnot hp
  have hpart := ppFinset_lcmAnchor_and_grh8_partition B
  have hnum_q : (∏ n ∈ ppEvenDepth B, (n.minFac : ℚ)) = (lcmAnchor (Nat.sqrt B) : ℚ) := by
    have hq : (∏ n ∈ ppEvenDepth B, (n.minFac : ℚ)) = ((∏ n ∈ ppEvenDepth B, n.minFac : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hq, hpart.2.2.1]
  have hden1_q : (∏ n ∈ ppOddDepth1 B, (n.minFac : ℚ)) = (primorialAnchor B : ℚ) := by
    have hq : (∏ n ∈ ppOddDepth1 B, (n.minFac : ℚ)) = ((∏ n ∈ ppOddDepth1 B, n.minFac : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hq, hpart.2.1]
  have hden3_q : (∏ n ∈ ppOddDepthGe3 B, (n.minFac : ℚ)) = (oddGeThreePowAnchor B : ℚ) := by
    have hq : (∏ n ∈ ppOddDepthGe3 B, (n.minFac : ℚ)) = ((∏ n ∈ ppOddDepthGe3 B, n.minFac : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hq, hpart.2.2.2.1]
  rw [hnum_set, hden_set, Finset.prod_union hdisj_odd, hnum_q, hden1_q, hden3_q]

-- ============================================================================
-- SECTION 4 (`GRH43b.5`): `#085` `k`-ROOT CIRCLE SWITCH & `GRH32` HEMISPHERE
-- ============================================================================

/-- **`#085` `k`-Root Circle Switch Coupled to `GRH32` Deuring–Heilbronn Hemisphere Widening:**
    1. Every 5iBER grid point `(t_wave, r_slot)` (`1 ≤ t_wave`) sits on the `k`-th `#085` circle
       `|w - (k - 1)| = k` and lifts to `Re(s) = 1 / (2k)` (hitting `Re(s) = 1/2` at `k = 1`);
    2. Coupled with `GRH32` (`DeuringHeilbronnStripHypothesis` modulo real primitive `χ₁ mod N₁`),
       all distinct primitive `χ mod N` (`2 ≤ N ≤ Q`) remain zero-free inside the widened
       South-Pole open disk `Metric.ball 0 r_DH`. -/
theorem allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge
    (C : DeuringHeilbronnStripContract) {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q)
    (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q) {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁)
    (hDH : DeuringHeilbronnStripHypothesis C Q χ₁ β₁) :
    (∀ {k t_wave r_slot : ℕ}, 1 ≤ k → 1 ≤ t_wave →
      Complex.normSq (kRootTowerGridLift k t_wave r_slot - ((k : ℂ) - 1)) = (k : ℝ) ^ 2 ∧
      mobiusUnitInversionInv (kRootTowerGridLift k t_wave r_slot) =
        (1 / (2 * (k : ℂ))) + Complex.I * ((r_slot : ℂ) / (2 * (k : ℂ) * (t_wave : ℂ)))) ∧
    (∀ {t_wave r_slot : ℕ}, 1 ≤ t_wave →
      (mobiusUnitInversionInv (kRootTowerGridLift 1 t_wave r_slot)).re = 1 / 2) ∧
    (let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ))
     let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
     let r_DH : ℝ := max r_Page (dhWidth C ε Q)
     (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
       χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
       ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
     (ε < C.c₂ * Real.exp (-(1 / 18732 : ℝ) / C.c₁) → r_Page < C.δ_abs → r_Page < r_DH)) := by
  refine ⟨fun hk ht => kRootTowerGridLift_maps_to_evenRoot_line hk ht, fun {t_wave r_slot} ht => ?_,
    deuring_heilbronn_window_hemisphere_widening C hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page hDH⟩
  rw [(kRootTowerGridLift_maps_to_evenRoot_line (le_refl 1) ht).2]
  have hrew : (1 / (2 * ((1 : ℕ) : ℂ)) +
      Complex.I * ((r_slot : ℂ) / (2 * ((1 : ℕ) : ℂ) * (t_wave : ℂ)))) =
      (((1 / 2 : ℝ) : ℂ) + Complex.I * (((r_slot : ℝ) / (2 * (t_wave : ℝ)) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hrew, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im]
  ring

end

#print axioms allK_powerAbsorber_unique_factorization
#print axioms eft_allK_logFree_euler_reconstitution
#print axioms allK_powerAbsorber_euler_decoupling_on_re_gt_one
#print axioms ppFinset_lcmAnchor_and_grh8_partition
#print axioms rationalFlickerCharRatio_ppFinset_lcmAnchor_law
#print axioms allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge

