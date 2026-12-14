module

public import RiemannHypothesis.Research.LemniscateSpineUnificationAndPrimeOuterVoidBridge
public import RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge
public import RiemannHypothesis.Research.ProjectiveCircleLemniscateAndCatalanBridge
public import Operations.OMC.NativeOmegaV4_OSPBridge
public import Goldbach.Research.PairedContinuation.EisensteinComplexOMCPvenGuardAndConeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AlgebraicCompletionQAMAndLemniscateSwitchBridge

open Complex Real
open scoped Classical BigOperators
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (bigOmega5UP bigOmega5UP_mul omegaQuarterTurnRotor)
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge
  (rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (bangZeroCircleSwitch)
open ExactFlickerTheorem.RiemannHypothesis.Research.ProjectiveCircleLemniscateAndCatalanBridge
  (bangZeroCircleSwitch_hyperbola_lemniscate bangZeroCircleSwitch_neg_hyperbola_lemniscate)
open ExactFlickerTheorem.RiemannHypothesis.Research.LemniscateSpineUnificationAndPrimeOuterVoidBridge
  (lemniscate_prime_outer_lobe_void_iff)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge
  (qamOmegaSignal qamOmegaSignal_mul)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.EisensteinComplexOMCPvenGuardAndConeBridge
  (eisenOne2D eisenOmega2D eisenAdd2D eisenMul2D eisenNormSqZ2D eisenOmega2D_minpoly)

@[expose] public section

/-!
# Run 16 (`16-M1`) — Algebraic Completion QAM (`ℤ[i]`, `ℤ[ω]`), `90°` Lemniscate Switch,
  and Signed-Factor Mod-4 Phase-Bin Decomposition

Quarantined `ℝ`/`ℂ` bridge (`LAW-5`, `< 500` lines):
1. `qamOmegaSignal_completion_split_and_pair_sign_flip`: Complete/Incomplete split of `14A-M2`
   `qamOmegaSignal Complex.I Θ`, full multiplicativity (`t * Real.log n`), and `-1` 2-step flip.
2. `eisenstein_threeStep_and_conjugate_completion_clock`: canonical `ω = -1/2 + (√3 / 2) * I`,
   faithful `ℤ[ω] ↪ ℂ` embedding, 3-step (`1+1+1 ≡ 0 [MOD 3]`) & 2-step conjugate (`1+2 ≡ 0`) clocks.
3. `lemniscate_quarterTurn_switch_and_antipodal_return`: `z ↦ I * z` switching horizontal/vertical
   `#085` Bernoulli lemniscates, antipodal return (`I^2 * z = -z`), identity (`I^4 * z = z`), and `15-M5` weld.
4. `sgcounter_signed_factor_rotation_and_mod4_phase_bins`: signed factor rotation with `#085`
   negative-ray switch and truncation-safe `mod4PhaseBin Ω_L Ω_U a := (Ω_L a + 3 * Ω_U a) % 4`.
-/

-- SECTION 1: COMPLETE VS. INCOMPLETE QAM SPLIT & 2-STEP `-1` SIGN FLIP

/-- Complete (even-`bigOmega5UP`, real-rotor) component of `qamOmegaSignal Complex.I Θ`. -/
noncomputable def qamCompletePart (Θ : ℕ → ℝ) (n : ℕ) : ℂ :=
  if Even (bigOmega5UP n) then (-1 : ℂ) ^ (bigOmega5UP n / 2) * Complex.exp (Complex.I * (Θ n : ℂ)) else 0

/-- Incomplete (odd-`bigOmega5UP`, imaginary-rotor prefactor) component of `qamOmegaSignal Complex.I Θ`. -/
noncomputable def qamIncompletePart (Θ : ℕ → ℝ) (n : ℕ) : ℂ :=
  if Odd (bigOmega5UP n) then (-1 : ℂ) ^ (bigOmega5UP n / 2) * Complex.exp (Complex.I * (Θ n : ℂ)) else 0

private lemma pow_I_two_mul (k : ℕ) : (Complex.I : ℂ) ^ (2 * k) = (-1 : ℂ) ^ k := by
  rw [pow_mul, Complex.I_sq]

private lemma pow_I_two_mul_add_one (k : ℕ) : (Complex.I : ℂ) ^ (2 * k + 1) = Complex.I * (-1 : ℂ) ^ k := by
  rw [pow_succ, pow_I_two_mul, mul_comm]

/-- **QAM Completion Split & 2-Step `-1` Sign Flip (`16-M1` Theorem 1):**
    Decomposes `14A-M2`'s `qamOmegaSignal Complex.I Θ n` into its Complete (even `bigOmega5UP`,
    real rotor `(-1)^k`) and `Complex.I *` Incomplete (odd `bigOmega5UP`, imaginary rotor
    `I * (-1)^k`) channels aligned with `#148`'s `NativeOmegaV4` rotor, proves full multiplicativity
    for additive phases `Θ` (with explicit `t * Real.log n` corollary), and proves the exact `-1`
    sign flip on every 2-step odd+odd completion. -/
theorem qamOmegaSignal_completion_split_and_pair_sign_flip
    (Θ : ℕ → ℝ)
    (hΘ : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → Θ (x * y) = Θ x + Θ y) :
    (∀ n : ℕ,
      qamOmegaSignal Complex.I Θ n = qamCompletePart Θ n + Complex.I * qamIncompletePart Θ n ∧
      (Even (bigOmega5UP n) →
        qamOmegaSignal Complex.I Θ n =
          (-1 : ℂ) ^ (bigOmega5UP n / 2) * Complex.exp (Complex.I * (Θ n : ℂ)) ∧
        qamIncompletePart Θ n = 0 ∧
        (omegaQuarterTurnRotor (bigOmega5UP n)).im = 0) ∧
      (Odd (bigOmega5UP n) →
        qamOmegaSignal Complex.I Θ n =
          Complex.I * ((-1 : ℂ) ^ (bigOmega5UP n / 2) * Complex.exp (Complex.I * (Θ n : ℂ))) ∧
        qamCompletePart Θ n = 0 ∧
        (omegaQuarterTurnRotor (bigOmega5UP n)).re = 0)) ∧
    (∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
      qamOmegaSignal Complex.I Θ (a * b) =
        qamOmegaSignal Complex.I Θ a * qamOmegaSignal Complex.I Θ b) ∧
    (∀ (t : ℝ) {a b : ℕ}, a ≠ 0 → b ≠ 0 →
      qamOmegaSignal Complex.I (fun n => t * Real.log (n : ℝ)) (a * b) =
        qamOmegaSignal Complex.I (fun n => t * Real.log (n : ℝ)) a *
          qamOmegaSignal Complex.I (fun n => t * Real.log (n : ℝ)) b) ∧
    (∀ (k m : ℕ),
      (Complex.I : ℂ) ^ (2 * k + 1) * (Complex.I : ℂ) ^ (2 * m + 1) = (-1 : ℂ) ^ (k + m + 1) ∧
      (-1 : ℂ) ^ (k + m + 1) = -((-1 : ℂ) ^ k * (-1 : ℂ) ^ m)) ∧
    (∀ {a b k m : ℕ}, a ≠ 0 → b ≠ 0 →
      bigOmega5UP a = 2 * k + 1 → bigOmega5UP b = 2 * m + 1 →
      Even (bigOmega5UP (a * b)) ∧
      qamOmegaSignal Complex.I Θ (a * b) =
        -((-1 : ℂ) ^ k * (-1 : ℂ) ^ m) * Complex.exp (Complex.I * ((Θ a + Θ b : ℝ) : ℂ))) := by
  have hΘ1 : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Θ (x * y) = Θ x + Θ y :=
    fun x y hx hy => hΘ x y (Nat.pos_iff_ne_zero.mp hx) (Nat.pos_iff_ne_zero.mp hy)
  have hmul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
      qamOmegaSignal Complex.I Θ (a * b) = qamOmegaSignal Complex.I Θ a * qamOmegaSignal Complex.I Θ b :=
    fun ha hb => qamOmegaSignal_mul Complex.I hΘ1 (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
  have hflip : ∀ (k m : ℕ),
      (Complex.I : ℂ) ^ (2 * k + 1) * (Complex.I : ℂ) ^ (2 * m + 1) = (-1 : ℂ) ^ (k + m + 1) ∧
      (-1 : ℂ) ^ (k + m + 1) = -((-1 : ℂ) ^ k * (-1 : ℂ) ^ m) := fun k m =>
    ⟨by rw [← pow_add, show 2 * k + 1 + (2 * m + 1) = 2 * (k + m + 1) by ring, pow_I_two_mul],
     by rw [pow_succ, pow_add]; ring⟩
  refine ⟨fun n => ?_, hmul, fun t {a b} ha hb => ?_, hflip, ?_⟩
  · set q := bigOmega5UP n / 2
    have hev_eq : Even (bigOmega5UP n) →
        qamOmegaSignal Complex.I Θ n = (-1 : ℂ) ^ q * Complex.exp (Complex.I * (Θ n : ℂ)) := fun hev => by
      have hm := Nat.even_iff.mp hev
      have hd : 2 * q + bigOmega5UP n % 2 = bigOmega5UP n := Nat.div_add_mod (bigOmega5UP n) 2
      unfold qamOmegaSignal; rw [show bigOmega5UP n = 2 * q by linarith, pow_I_two_mul]
    have hodd_eq : Odd (bigOmega5UP n) →
        qamOmegaSignal Complex.I Θ n =
          Complex.I * ((-1 : ℂ) ^ q * Complex.exp (Complex.I * (Θ n : ℂ))) := fun hodd => by
      have hm := Nat.odd_iff.mp hodd
      have hd : 2 * q + bigOmega5UP n % 2 = bigOmega5UP n := Nat.div_add_mod (bigOmega5UP n) 2
      unfold qamOmegaSignal; rw [show bigOmega5UP n = 2 * q + 1 by linarith, pow_I_two_mul_add_one, mul_assoc]
    refine ⟨?_, fun hev => ?_, fun hodd => ?_⟩
    · rcases Nat.even_or_odd (bigOmega5UP n) with hev | hodd
      · have hnot : ¬ Odd (bigOmega5UP n) := Nat.not_odd_iff_even.mpr hev
        simp only [qamCompletePart, qamIncompletePart, hev, hnot, ↓reduceIte, mul_zero, add_zero]
        exact hev_eq hev
      · have hnot : ¬ Even (bigOmega5UP n) := Nat.not_even_iff_odd.mpr hodd
        simp only [qamCompletePart, qamIncompletePart, hnot, hodd, ↓reduceIte, zero_add]
        exact hodd_eq hodd
    · exact ⟨hev_eq hev, by simp only [qamIncompletePart, Nat.not_odd_iff_even.mpr hev, ↓reduceIte],
        ((rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd n).1 (Nat.even_iff.mp hev)).1⟩
    · exact ⟨hodd_eq hodd, by simp only [qamCompletePart, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte],
        ((rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd n).2 (Nat.odd_iff.mp hodd)).1⟩
  · refine qamOmegaSignal_mul Complex.I (fun x y hx hy => ?_) (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hx))
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hy)), mul_add]
  intro a b k m ha hb hka hmb
  have hab_om : bigOmega5UP (a * b) = 2 * (k + m + 1) := by
    rw [bigOmega5UP_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb), hka, hmb]; ring
  refine ⟨⟨k + m + 1, by linarith⟩, ?_⟩
  rw [hmul ha hb]; unfold qamOmegaSignal; rw [hka, hmb]
  calc (Complex.I : ℂ) ^ (2 * k + 1) * Complex.exp (Complex.I * (Θ a : ℂ)) *
        ((Complex.I : ℂ) ^ (2 * m + 1) * Complex.exp (Complex.I * (Θ b : ℂ)))
      = ((Complex.I : ℂ) ^ (2 * k + 1) * (Complex.I : ℂ) ^ (2 * m + 1)) *
          (Complex.exp (Complex.I * (Θ a : ℂ)) * Complex.exp (Complex.I * (Θ b : ℂ))) := by ring
    _ = -((-1 : ℂ) ^ k * (-1 : ℂ) ^ m) * Complex.exp (Complex.I * ((Θ a + Θ b : ℝ) : ℂ)) := by
          rw [(hflip k m).1, (hflip k m).2, ← Complex.exp_add]
          congr 2; push_cast; ring

-- ============================================================================
-- SECTION 2: EISENSTEIN 3-STEP & CONJUGATE COMPLETION CLOCK (`ℤ[ω] ↪ ℂ`)
-- ============================================================================

/-- Canonical primitive cube root of unity `ω = e^{2πi/3} = -1/2 + (√3 / 2) * I`
    satisfying `ω^2 + ω + 1 = 0` and `ω^3 = 1` (strictly distinct from period-6 `e^{iπ/3} = -ω^2`). -/
noncomputable def eisensteinCubeRoot : ℂ :=
  (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- Complex embedding `ℤ[ω] ↪ ℂ` matching `EisensteinComplexOMC`'s `(a, b) ↦ a + b * ω`. -/
noncomputable def toComplexEisen (α : ℤ × ℤ) : ℂ :=
  (α.1 : ℂ) + (α.2 : ℂ) * eisensteinCubeRoot

private lemma eisensteinCubeRoot_re : eisensteinCubeRoot.re = -1 / 2 := by
  simp [eisensteinCubeRoot]

private lemma eisensteinCubeRoot_im : eisensteinCubeRoot.im = Real.sqrt 3 / 2 := by
  simp [eisensteinCubeRoot]

private lemma eisensteinCubeRoot_sq_add_add_one :
    eisensteinCubeRoot ^ 2 + eisensteinCubeRoot + 1 = 0 := by
  have hs3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
      eisensteinCubeRoot_re, eisensteinCubeRoot_im]
    nlinarith [hs3]
  · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im,
      eisensteinCubeRoot_re, eisensteinCubeRoot_im]
    ring

private lemma eisensteinCubeRoot_cube : eisensteinCubeRoot ^ 3 = 1 := by
  linear_combination (eisensteinCubeRoot - 1) * eisensteinCubeRoot_sq_add_add_one

private lemma eisensteinCubeRoot_pow_of_mod3_zero {m : ℕ} (hm : m % 3 = 0) :
    eisensteinCubeRoot ^ m = 1 := by
  have hdiv : 3 * (m / 3) = m := by linarith [Nat.div_add_mod m 3]
  rw [← hdiv, pow_mul, eisensteinCubeRoot_cube, one_pow]

/-- **Eisenstein 3-Step & Conjugate Completion Clock (`16-M1` Theorem 2):**
    Locks the canonical cube root `eisensteinCubeRoot = -1/2 + (√3 / 2) * I` (`ω^2 + ω + 1 = 0`,
    `ω^3 = 1`, `ω ≠ 1`, `conj ω = ω^2`), embeds `EisensteinComplexOMC`'s `ℤ[ω]` ring and norm
    faithfully into `ℂ`, proves 3-step completion (`1 + 1 + 1 ≡ 0 [MOD 3]`) lifted to
    `bigOmega5UP (a * b * c)`, and proves the 2-step conjugate completion corollary
    (`1 + 2 ≡ 0 [MOD 3]` via `ω * ω^2 = 1`). -/
theorem eisenstein_threeStep_and_conjugate_completion_clock :
    (eisensteinCubeRoot ^ 2 + eisensteinCubeRoot + 1 = 0 ∧
     eisensteinCubeRoot ^ 3 = 1 ∧
     eisensteinCubeRoot ≠ 1 ∧
     starRingEnd ℂ eisensteinCubeRoot = eisensteinCubeRoot ^ 2 ∧
     eisensteinCubeRoot * starRingEnd ℂ eisensteinCubeRoot = 1) ∧
    ((∀ α β : ℤ × ℤ, toComplexEisen (eisenMul2D α β) = toComplexEisen α * toComplexEisen β) ∧
     (∀ α : ℤ × ℤ, Complex.normSq (toComplexEisen α) = (eisenNormSqZ2D α : ℝ)) ∧
     eisenAdd2D (eisenAdd2D (eisenMul2D eisenOmega2D eisenOmega2D) eisenOmega2D) eisenOne2D = (0, 0)) ∧
    (∀ Ω_a Ω_b Ω_c : ℕ, Ω_a % 3 = 1 → Ω_b % 3 = 1 → Ω_c % 3 = 1 →
      (Ω_a + Ω_b + Ω_c) % 3 = 0 ∧ eisensteinCubeRoot ^ (Ω_a + Ω_b + Ω_c) = 1) ∧
    (∀ {a b c : ℕ}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      bigOmega5UP a % 3 = 1 → bigOmega5UP b % 3 = 1 → bigOmega5UP c % 3 = 1 →
      bigOmega5UP (a * b * c) % 3 = 0 ∧ eisensteinCubeRoot ^ bigOmega5UP (a * b * c) = 1) ∧
    (∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
      bigOmega5UP a % 3 = 1 → bigOmega5UP b % 3 = 2 →
      bigOmega5UP (a * b) % 3 = 0 ∧ eisensteinCubeRoot ^ bigOmega5UP (a * b) = 1) := by
  have hmin := eisensteinCubeRoot_sq_add_add_one
  have hcube := eisensteinCubeRoot_cube
  have hs3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne1 : eisensteinCubeRoot ≠ 1 := fun h => by
    have hre := congrArg Complex.re h
    rw [eisensteinCubeRoot_re, Complex.one_re] at hre; linarith
  have hconj : starRingEnd ℂ eisensteinCubeRoot = eisensteinCubeRoot ^ 2 := by
    apply Complex.ext
    · simp only [Complex.conj_re, sq, Complex.mul_re, eisensteinCubeRoot_re, eisensteinCubeRoot_im]
      nlinarith [hs3]
    · simp only [Complex.conj_im, sq, Complex.mul_im, eisensteinCubeRoot_re, eisensteinCubeRoot_im]
      ring
  have hmul_conj : eisensteinCubeRoot * starRingEnd ℂ eisensteinCubeRoot = 1 := by
    rw [hconj, show eisensteinCubeRoot * eisensteinCubeRoot ^ 2 = eisensteinCubeRoot ^ 3 by ring,
      hcube]
  have hembed_mul : ∀ α β : ℤ × ℤ,
      toComplexEisen (eisenMul2D α β) = toComplexEisen α * toComplexEisen β := by
    intro α β; unfold toComplexEisen eisenMul2D; push_cast
    linear_combination (α.2 : ℂ) * (β.2 : ℂ) * (-hmin)
  have hembed_ns : ∀ α : ℤ × ℤ, Complex.normSq (toComplexEisen α) = (eisenNormSqZ2D α : ℝ) := by
    intro α
    have hre : (toComplexEisen α).re = (α.1 : ℝ) - (α.2 : ℝ) / 2 := by
      simp only [toComplexEisen, Complex.add_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, eisensteinCubeRoot_re, eisensteinCubeRoot_im]; ring
    have him : (toComplexEisen α).im = (α.2 : ℝ) * (Real.sqrt 3 / 2) := by
      simp only [toComplexEisen, Complex.add_im, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, eisensteinCubeRoot_re, eisensteinCubeRoot_im]; ring
    rw [Complex.normSq_apply, hre, him]; unfold eisenNormSqZ2D; push_cast; nlinarith [hs3]
  have h3arith : ∀ Ω_a Ω_b Ω_c : ℕ, Ω_a % 3 = 1 → Ω_b % 3 = 1 → Ω_c % 3 = 1 →
      (Ω_a + Ω_b + Ω_c) % 3 = 0 ∧ eisensteinCubeRoot ^ (Ω_a + Ω_b + Ω_c) = 1 := by
    intro Ω_a Ω_b Ω_c ha hb hc
    have hmod : (Ω_a + Ω_b + Ω_c) % 3 = 0 := by
      rw [Nat.add_mod, Nat.add_mod Ω_a Ω_b 3, ha, hb, hc]
    exact ⟨hmod, eisensteinCubeRoot_pow_of_mod3_zero hmod⟩
  refine ⟨⟨hmin, hcube, hne1, hconj, hmul_conj⟩,
    ⟨hembed_mul, hembed_ns, eisenOmega2D_minpoly⟩, h3arith, ?_, ?_⟩
  · intro a b c ha hb hc hma hmb hmc
    have hab_pos : 1 ≤ a * b := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
    rw [bigOmega5UP_mul hab_pos (Nat.pos_of_ne_zero hc),
      bigOmega5UP_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)]
    exact h3arith _ _ _ hma hmb hmc
  · intro a b ha hb hma hmb
    have hmod : bigOmega5UP (a * b) % 3 = 0 := by
      rw [bigOmega5UP_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb), Nat.add_mod, hma, hmb]
    exact ⟨hmod, eisensteinCubeRoot_pow_of_mod3_zero hmod⟩

-- ============================================================================
-- SECTION 3: QUARTER-TURN LEMNISCATE SWITCH & ANTIPODAL REAL-LOBE RETURN
-- ============================================================================

/-- **Quarter-Turn Lemniscate Switch & Antipodal Return (`16-M1` Theorem 3):**
    Under `z ↦ I * z`:
    - Norm is preserved (`‖I * z‖ = ‖z‖`) and hyperbola sign flips (`((I*z)*(I*z)).re = -(z*z).re`);
    - `#085`'s `bangZeroCircleSwitch` commutes up to `-I`, bijectively switching horizontal real
      and vertical imaginary Bernoulli lemniscate lobes;
    - Step 2 (`I^2 * z = -z`) returns to the **antipodal real lobe** (`-z`) and Step 4
      (`I^4 * z = z`) closes identity;
    - Welded directly to `15-M5`'s `lemniscate_prime_outer_lobe_void_iff`. -/
theorem lemniscate_quarterTurn_switch_and_antipodal_return :
    (∀ z : ℂ,
      ‖Complex.I * z‖ = ‖z‖ ∧
      ((Complex.I * z) * (Complex.I * z)).re = -(z * z).re ∧
      Complex.I * ((-Complex.I) * z) = z ∧
      (-Complex.I) * (Complex.I * z) = z ∧
      Complex.I ^ 2 * z = -z ∧
      Complex.I ^ 4 * z = z) ∧
    (∀ (n : ℝ) (w : ℂ),
      let wRot := Complex.I * w
      ((wRot.re ^ 2 + wRot.im ^ 2) ^ 2 = -n * (wRot.re ^ 2 - wRot.im ^ 2) ↔
        (w.re ^ 2 + w.im ^ 2) ^ 2 = n * (w.re ^ 2 - w.im ^ 2)) ∧
      (((-w).re ^ 2 + (-w).im ^ 2) ^ 2 = n * ((-w).re ^ 2 - (-w).im ^ 2) ↔
        (w.re ^ 2 + w.im ^ 2) ^ 2 = n * (w.re ^ 2 - w.im ^ 2))) ∧
    (∀ {n : ℝ} {z : ℂ}, 0 ≤ n → z ≠ 0 → (z * z).re = n →
      let w := bangZeroCircleSwitch (Real.sqrt n) z
      let wImag := bangZeroCircleSwitch (Real.sqrt n) (Complex.I * z)
      let wAnti := bangZeroCircleSwitch (Real.sqrt n) (Complex.I ^ 2 * z)
      let wRet := bangZeroCircleSwitch (Real.sqrt n) (Complex.I ^ 4 * z)
      wImag = (-Complex.I) * w ∧
      wAnti = -w ∧
      wRet = w ∧
      (w.re ^ 2 + w.im ^ 2) ^ 2 = n * (w.re ^ 2 - w.im ^ 2) ∧
      (wImag.re ^ 2 + wImag.im ^ 2) ^ 2 = -n * (wImag.re ^ 2 - wImag.im ^ 2) ∧
      (wAnti.re ^ 2 + wAnti.im ^ 2) ^ 2 = n * (wAnti.re ^ 2 - wAnti.im ^ 2)) ∧
    (∀ {N : ℕ} {R : ℝ}, 2 ≤ N → 0 < R →
      (Nat.Prime N ↔
        (N.divisors.filter (fun (d : ℕ) =>
          R ^ 4 / (1 + (N : ℝ) ^ 2) <
            R ^ 4 / ((d : ℝ) ^ 2 + ((N / d : ℕ) : ℝ) ^ 2))) = ∅)) := by
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
  have hqt : ∀ z : ℂ,
      ‖Complex.I * z‖ = ‖z‖ ∧
      ((Complex.I * z) * (Complex.I * z)).re = -(z * z).re ∧
      Complex.I * ((-Complex.I) * z) = z ∧
      (-Complex.I) * (Complex.I * z) = z ∧
      Complex.I ^ 2 * z = -z ∧
      Complex.I ^ 4 * z = z := fun z =>
    ⟨by rw [norm_mul, Complex.norm_I, one_mul],
     by rw [show (Complex.I * z) * (Complex.I * z) = -(z * z) by
          linear_combination (z * z) * Complex.I_mul_I, Complex.neg_re],
     by linear_combination -z * Complex.I_mul_I,
     by linear_combination -z * Complex.I_mul_I,
     by rw [Complex.I_sq]; ring,
     by rw [hI4, one_mul]⟩
  have hbij : ∀ (n : ℝ) (w : ℂ),
      let wRot := Complex.I * w
      ((wRot.re ^ 2 + wRot.im ^ 2) ^ 2 = -n * (wRot.re ^ 2 - wRot.im ^ 2) ↔
        (w.re ^ 2 + w.im ^ 2) ^ 2 = n * (w.re ^ 2 - w.im ^ 2)) ∧
      (((-w).re ^ 2 + (-w).im ^ 2) ^ 2 = n * ((-w).re ^ 2 - (-w).im ^ 2) ↔
        (w.re ^ 2 + w.im ^ 2) ^ 2 = n * (w.re ^ 2 - w.im ^ 2)) := by
    intro n w; dsimp only
    rw [show (Complex.I * w).re = -w.im by simp, show (Complex.I * w).im = w.re by simp]
    refine ⟨?_, by simp only [Complex.neg_re, Complex.neg_im, neg_sq]⟩
    rw [show (-w.im) ^ 2 + w.re ^ 2 = w.re ^ 2 + w.im ^ 2 by ring,
        show -n * ((-w.im) ^ 2 - w.re ^ 2) = n * (w.re ^ 2 - w.im ^ 2) by ring]
  have hswitch : ∀ {n : ℝ} {z : ℂ}, 0 ≤ n → z ≠ 0 → (z * z).re = n →
      let w := bangZeroCircleSwitch (Real.sqrt n) z
      let wImag := bangZeroCircleSwitch (Real.sqrt n) (Complex.I * z)
      let wAnti := bangZeroCircleSwitch (Real.sqrt n) (Complex.I ^ 2 * z)
      let wRet := bangZeroCircleSwitch (Real.sqrt n) (Complex.I ^ 4 * z)
      wImag = (-Complex.I) * w ∧
      wAnti = -w ∧
      wRet = w ∧
      (w.re ^ 2 + w.im ^ 2) ^ 2 = n * (w.re ^ 2 - w.im ^ 2) ∧
      (wImag.re ^ 2 + wImag.im ^ 2) ^ 2 = -n * (wImag.re ^ 2 - wImag.im ^ 2) ∧
      (wAnti.re ^ 2 + wAnti.im ^ 2) ^ 2 = n * (wAnti.re ^ 2 - wAnti.im ^ 2) := by
    intro n z hn hz hhyp; dsimp only
    have hImag_eq : bangZeroCircleSwitch (Real.sqrt n) (Complex.I * z) =
        (-Complex.I) * bangZeroCircleSwitch (Real.sqrt n) z := by
      unfold bangZeroCircleSwitch
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, Complex.inv_I]; ring
    have hAnti_eq : bangZeroCircleSwitch (Real.sqrt n) (Complex.I ^ 2 * z) =
        -bangZeroCircleSwitch (Real.sqrt n) z := by
      rw [(hqt z).2.2.2.2.1]; unfold bangZeroCircleSwitch; rw [div_neg]
    have hRet_eq : bangZeroCircleSwitch (Real.sqrt n) (Complex.I ^ 4 * z) =
        bangZeroCircleSwitch (Real.sqrt n) z := by
      rw [(hqt z).2.2.2.2.2]
    have hlemReal := (bangZeroCircleSwitch_hyperbola_lemniscate hn hz hhyp).1
    have hlemImag := (bangZeroCircleSwitch_neg_hyperbola_lemniscate hn
      (mul_ne_zero Complex.I_ne_zero hz) (by rw [(hqt z).2.1, hhyp])).1
    have hlemAnti := (hbij n (bangZeroCircleSwitch (Real.sqrt n) z)).2.mpr hlemReal
    exact ⟨hImag_eq, hAnti_eq, hRet_eq, hlemReal, hlemImag, by rw [hAnti_eq]; exact hlemAnti⟩
  exact ⟨hqt, hbij, hswitch,
    fun {N R} hN hR => (lemniscate_prime_outer_lobe_void_iff (N := N) hN (R := R) hR).2.1⟩

-- ============================================================================
-- SECTION 4: SIGNED FACTOR ROTATION & TRUNCATION-SAFE MOD-4 PHASE BINS
-- ============================================================================

/-- Truncation-safe `ℕ` mod-4 relative phase bin `(Ω_L a + 3 * Ω_U a) % 4` representing
    `Ω_L a - Ω_U a (mod 4)` with zero `ℕ` subtraction underflow. -/
def mod4PhaseBin {α : Type*} (Ω_L Ω_U : α → ℕ) (a : α) : ℕ :=
  (Ω_L a + 3 * Ω_U a) % 4

private lemma pow_I_mul_conj_pow_I (m n : ℕ) :
    (Complex.I : ℂ) ^ m * starRingEnd ℂ ((Complex.I : ℂ) ^ n) =
      (Complex.I : ℂ) ^ ((m + 3 * n) % 4) := by
  have hI3 : -Complex.I = (Complex.I : ℂ) ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, Complex.I_sq]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
  have hdiv := Nat.div_add_mod (m + 3 * n) 4
  calc (Complex.I : ℂ) ^ m * starRingEnd ℂ ((Complex.I : ℂ) ^ n)
      = (Complex.I : ℂ) ^ m * (starRingEnd ℂ Complex.I) ^ n := by rw [map_pow]
    _ = (Complex.I : ℂ) ^ m * ((Complex.I : ℂ) ^ 3) ^ n := by rw [Complex.conj_I, hI3]
    _ = (Complex.I : ℂ) ^ (m + 3 * n) := by rw [← pow_mul, ← pow_add]
    _ = ((Complex.I : ℂ) ^ 4) ^ ((m + 3 * n) / 4) * (Complex.I : ℂ) ^ ((m + 3 * n) % 4) := by
          rw [← pow_mul, ← pow_add, hdiv]
    _ = (Complex.I : ℂ) ^ ((m + 3 * n) % 4) := by rw [hI4, one_pow, one_mul]

private lemma mod4_cases (k : ℕ) : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num); generalize k % 4 = r at hlt
  rcases r with _ | _ | _ | _ | r'
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exfalso; linarith

/-- **Signed Factor Rotation & Mod-4 Phase-Bin Decomposition (`16-M1` Theorem 4):**
    - (a) Proves `(I * d) * e = I * n` and `(I * d) * (I * e) = -n` for `n = d * e`, matched to
      `#085` `bangZeroCircleSwitch` negative-ray switching `bangZeroCircleSwitch R (-n) = -bangZeroCircleSwitch R n`;
    - (b) Proves the exact truncation-safe `Finset` phase-bin count theorem for
      `∑ a ∈ S, I ^ (Ω_L a) * conj (I ^ (Ω_U a))` using `mod4PhaseBin Ω_L Ω_U a = (Ω_L a + 3 * Ω_U a) % 4`:
      `|S| = B 0 + B 1 + B 2 + B 3`, `Re = B 0 - B 2`, and `Im = B 1 - B 3`. -/
theorem sgcounter_signed_factor_rotation_and_mod4_phase_bins :
    (∀ (R : ℝ) (n d e : ℂ), n = d * e →
      (Complex.I * d) * e = Complex.I * n ∧
      (Complex.I * d) * (Complex.I * e) = -n ∧
      bangZeroCircleSwitch R ((Complex.I * d) * (Complex.I * e)) = -bangZeroCircleSwitch R n ∧
      bangZeroCircleSwitch R ((Complex.I * d) * e) = (-Complex.I) * bangZeroCircleSwitch R n) ∧
    (∀ {α : Type*} (S : Finset α) (Ω_L Ω_U : α → ℕ),
      let B : ℕ → ℕ := fun r => (S.filter (fun a => mod4PhaseBin Ω_L Ω_U a = r)).card
      let Z : ℂ := ∑ a ∈ S, (Complex.I : ℂ) ^ (Ω_L a) * starRingEnd ℂ ((Complex.I : ℂ) ^ (Ω_U a))
      S.card = B 0 + B 1 + B 2 + B 3 ∧
      Z.re = (B 0 : ℝ) - (B 2 : ℝ) ∧
      Z.im = (B 1 : ℝ) - (B 3 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro R n d e hde
    have h1 : (Complex.I * d) * e = Complex.I * n := by rw [hde]; ring
    have h2 : (Complex.I * d) * (Complex.I * e) = -n := by
      rw [hde]; linear_combination (d * e) * Complex.I_mul_I
    have h3 : bangZeroCircleSwitch R ((Complex.I * d) * (Complex.I * e)) =
        -bangZeroCircleSwitch R n := by
      rw [h2]; unfold bangZeroCircleSwitch; rw [div_neg]
    have h4 : bangZeroCircleSwitch R ((Complex.I * d) * e) =
        (-Complex.I) * bangZeroCircleSwitch R n := by
      rw [h1]; unfold bangZeroCircleSwitch
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, Complex.inv_I]; ring
    exact ⟨h1, h2, h3, h4⟩
  · intro α S Ω_L Ω_U; dsimp only
    set B : ℕ → ℕ := fun r => (S.filter (fun a => mod4PhaseBin Ω_L Ω_U a = r)).card
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, hI2]; ring
    have hcard : S.card = B 0 + B 1 + B 2 + B 3 := by
      calc S.card = ∑ _a ∈ S, (1 : ℕ) := by simp
        _ = ∑ a ∈ S, ((if mod4PhaseBin Ω_L Ω_U a = 0 then 1 else 0) +
              (if mod4PhaseBin Ω_L Ω_U a = 1 then 1 else 0) +
              (if mod4PhaseBin Ω_L Ω_U a = 2 then 1 else 0) +
              (if mod4PhaseBin Ω_L Ω_U a = 3 then 1 else 0)) :=
            Finset.sum_congr rfl fun a _ => by
              rcases mod4_cases (Ω_L a + 3 * Ω_U a) with h | h | h | h <;> simp [mod4PhaseBin, h]
        _ = B 0 + B 1 + B 2 + B 3 := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
              mul_one, B]
    have hre : (∑ a ∈ S, (Complex.I : ℂ) ^ (Ω_L a) *
        starRingEnd ℂ ((Complex.I : ℂ) ^ (Ω_U a))).re = (B 0 : ℝ) - (B 2 : ℝ) := by
      rw [Complex.re_sum]
      calc ∑ a ∈ S, ((Complex.I : ℂ) ^ (Ω_L a) * starRingEnd ℂ ((Complex.I : ℂ) ^ (Ω_U a))).re
          = ∑ a ∈ S, ((if mod4PhaseBin Ω_L Ω_U a = 0 then (1 : ℝ) else 0) -
              (if mod4PhaseBin Ω_L Ω_U a = 2 then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun a _ => by
              rw [pow_I_mul_conj_pow_I]
              rcases mod4_cases (Ω_L a + 3 * Ω_U a) with h | h | h | h <;>
                simp [mod4PhaseBin, h, hI2, hI3]
        _ = (B 0 : ℝ) - (B 2 : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, B]
    have him : (∑ a ∈ S, (Complex.I : ℂ) ^ (Ω_L a) *
        starRingEnd ℂ ((Complex.I : ℂ) ^ (Ω_U a))).im = (B 1 : ℝ) - (B 3 : ℝ) := by
      rw [Complex.im_sum]
      calc ∑ a ∈ S, ((Complex.I : ℂ) ^ (Ω_L a) * starRingEnd ℂ ((Complex.I : ℂ) ^ (Ω_U a))).im
          = ∑ a ∈ S, ((if mod4PhaseBin Ω_L Ω_U a = 1 then (1 : ℝ) else 0) -
              (if mod4PhaseBin Ω_L Ω_U a = 3 then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun a _ => by
              rw [pow_I_mul_conj_pow_I]
              rcases mod4_cases (Ω_L a + 3 * Ω_U a) with h | h | h | h <;>
                simp [mod4PhaseBin, h, hI2, hI3]
        _ = (B 1 : ℝ) - (B 3 : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, B]
    exact ⟨hcard, hre, him⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.AlgebraicCompletionQAMAndLemniscateSwitchBridge
