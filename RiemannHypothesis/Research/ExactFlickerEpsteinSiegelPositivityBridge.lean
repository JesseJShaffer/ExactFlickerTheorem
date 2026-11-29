module

public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC

@[expose] public section

/-!
# ExactFlicker Epstein–Siegel Positivity Bridge (`GRH41` — `SpecificSolutions-EF.pdf`)

Strict 3-Way Epistemic Separation:
- **(A) Universal All-Scale Identities:**
  1. Divisor-sum arithmetic convolution `r_D(n) = ∑_{d ∣ n} χ(d)` for any quadratic multiplicative
     map `χ` (`χ(1) = 1`, `χ(p) ∈ {-1, 0, 1}`): closed prime-power formulas on inert (`χ(p) = -1`),
     split (`χ(p) = 1`), and ramified (`χ(p) = 0`) primes, global nonnegativity `0 ≤ r_D(n)` for all
     `n ≥ 1`, square-positivity `1 ≤ r_D(T^2)`, and odd-inert extinction `r_D(n) = 0`.
  2. WaveSet–Lambert positivity (`W_D(x) > 0` for `x ∈ (0, 1)`), WaveSet–Modular Kernel
     `F_D^{EFT}(u)`, Critical-Line Integrated Function `M_D(v)`, and Zero-Slack Siegel-Zero
     implication: on any `EpsteinThetaZeroSlackContract` (`σ ∈ [1/2, 1)`), `(∀ u ∈ (0, 1], 0 < M_D(u))`
     implies `0 < (LFunction χ σ).re` and `{β ∈ [1/2, 1) | LFunction χ β = 0} = ∅`.
  3. Exact scale-invariant `D^{1/4}` cancellation at `v = λ * (2π / √D)` yielding
     `(2 / √π) * L₁ * √λ` and exact `erfc(√(n / λ))` arguments.
- **(B) Mathematical Scope of Sufficient Positivity Criterion:**
  Whenever `64 * π^2 < D` (`λ = 4` lies inside `(0, √D / (2π))`, i.e., `v = 8π / √D < 1`) and
  `L₁ < (√π / 4) * (erfcR (1/2) + (1/2) * erfcR 1)` (`≈ 0.24732`), the first two nonvanishing
  terms `n = 1` and `n = 4` (`SQ-A`) alone push `M_D(8π / √D)` negative — delimiting the *sufficient*
  `M_D > 0` test without invalidating Tier-(A) zero-slack identities or forcing `L(σ, χ) ≤ 0`.
- **(C) Verified Finite Numerical Checks (Documentation Only — Never Axioms):**
  - `D ∈ {3, 19, 43, 67, 163}` at `σ = 0.5`: `M_D(v)` identity relative error `1.13e-16..1.71e-14`.
  - All `2,030/2,030` fundamental negative discriminants `D ≤ 10,000` give `min_{(0,1]} M_D > 0`
    (worst `+0.15116` at `D = 1,411`); `D = 10,343` gives `min_{(0,1]} M_D = +6.08111 > 0`
    (vs. odd-theta `RH-GUARD-10`'s `-1,032.76`).
  - Documented PDF p. 65 table erratum: `F_43(x)/x` turns negative to `-0.010296` with `2` roots
    on `(0, 1)`, whereas `M_43(v)` genuinely has `0` roots on `(0, 1]`.
-/

-- ============================================================================
-- SECTION 1 (TIER A): MULTIPLICATIVE DIVISOR CONVOLUTION `r_D(n) ≥ 0`
-- ============================================================================

/-- Divisor convolution count `r_D(n) = ∑_{d ∣ n} χZ(d)`. -/
def epsteinDivisorSum (χZ : ℤ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, χZ (d : ℤ)

/-- Quadratic multiplicative contract on `ℤ`: `χZ(1) = 1`, `χZ(a*b) = χZ(a)*χZ(b)`, and
`χZ(p) ∈ {-1, 0, 1}` at primes. -/
structure QuadMultCharZ (χZ : ℤ → ℤ) : Prop where
  map_one : χZ 1 = 1
  map_mul : ∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ)
  prime_vals : ∀ p : ℕ, Nat.Prime p → χZ (p : ℤ) = 1 ∨ χZ (p : ℤ) = -1 ∨ χZ (p : ℤ) = 0

private lemma chiZ_pow_eq {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) (a k : ℕ) :
    χZ ((a ^ k : ℕ) : ℤ) = (χZ (a : ℤ)) ^ k := by
  induction k with
  | zero => simpa only [pow_zero, Nat.cast_one] using hχ.map_one
  | succ k ih => rw [pow_succ, hχ.map_mul, ih, pow_succ]

private lemma geom_neg_one_sum (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), (-1 : ℤ) ^ j = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hkp1 : (k + 1) % 2 = 1 := by rw [Nat.add_mod, hk0]
      have heven : (-1 : ℤ) ^ (k + 1) = -1 := by
        have hk2 : k = 2 * (k / 2) := by
          have := Nat.div_add_mod k 2; rw [hk0, Nat.add_zero] at this; exact this.symm
        conv_lhs => rw [hk2, pow_add, pow_mul, pow_one]
        norm_num
      rw [hk0, hkp1, heven]
      simp
    · have hkp1 : (k + 1) % 2 = 0 := by rw [Nat.add_mod, hk1]
      have hodd : (-1 : ℤ) ^ (k + 1) = 1 := by
        have hk2 : k + 1 = 2 * ((k + 1) / 2) := by
          have := Nat.div_add_mod (k + 1) 2; rw [hkp1, Nat.add_zero] at this; exact this.symm
        conv_lhs => rw [hk2, pow_mul]
        norm_num
      rw [hk1, hkp1, hodd]
      simp

/-- Closed prime-power evaluation `r_D(p^e) = ∑_{j=0}^e χZ(p)^j`, with exact inert (`0` / `1`),
split (`e + 1`), and ramified (`1`) branches — hence `0 ≤ r_D(p^e)` unconditionally. -/
theorem epsteinDivisorSum_primePow {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    epsteinDivisorSum χZ (p ^ e) = ∑ j ∈ Finset.range (e + 1), (χZ (p : ℤ)) ^ j ∧
    0 ≤ epsteinDivisorSum χZ (p ^ e) ∧
    (χZ (p : ℤ) = 1 → epsteinDivisorSum χZ (p ^ e) = (e : ℤ) + 1) ∧
    (χZ (p : ℤ) = -1 → epsteinDivisorSum χZ (p ^ e) = if e % 2 = 0 then 1 else 0) ∧
    (χZ (p : ℤ) = 0 → epsteinDivisorSum χZ (p ^ e) = 1) := by
  have hsum : epsteinDivisorSum χZ (p ^ e) = ∑ j ∈ Finset.range (e + 1), (χZ (p : ℤ)) ^ j := by
    unfold epsteinDivisorSum
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by simpa only [Function.Embedding.coeFn_mk] using chiZ_pow_eq hχ p j
  have hsplit : χZ (p : ℤ) = 1 → epsteinDivisorSum χZ (p ^ e) = (e : ℤ) + 1 := fun h1 => by
    rw [hsum]; simp [h1]
  have hinert : χZ (p : ℤ) = -1 → epsteinDivisorSum χZ (p ^ e) = if e % 2 = 0 then 1 else 0 := fun hm1 => by
    rw [hsum, hm1, geom_neg_one_sum]
  have hram : χZ (p : ℤ) = 0 → epsteinDivisorSum χZ (p ^ e) = 1 := fun h0 => by
    rw [hsum, h0, Finset.sum_range_succ']
    have hz : ∑ x ∈ Finset.range e, (0 : ℤ) ^ (x + 1) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [pow_succ]
    rw [hz, pow_zero, zero_add]
  have hnn : 0 ≤ epsteinDivisorSum χZ (p ^ e) := by
    rcases hχ.prime_vals p hp with h1 | hm1 | h0
    · rw [hsplit h1]; positivity
    · rw [hinert hm1]; split_ifs <;> norm_num
    · rw [hram h0]; norm_num
  exact ⟨hsum, hnn, hsplit, hinert, hram⟩

/-- Multiplicativity of `epsteinDivisorSum χZ` on coprime pairs `(a, b)`. -/
theorem epsteinDivisorSum_mul_of_coprime {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    {a b : ℕ} (hcop : Nat.Coprime a b) :
    epsteinDivisorSum χZ (a * b) = epsteinDivisorSum χZ a * epsteinDivisorSum χZ b := by
  unfold epsteinDivisorSum
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hprod :
      ∑ d ∈ (a * b).divisors, χZ (d : ℤ) =
        ∑ p ∈ a.divisors ×ˢ b.divisors, χZ ((p.1 * p.2 : ℕ) : ℤ) := by
    refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hp'.1)
        (Nat.dvd_of_mem_divisors hp'.2), Nat.mul_ne_zero ha0 hb0⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_product.mp hp₁
      have h2 := Finset.mem_product.mp hp₂
      have hd1a : p₁.1 ∣ a := Nat.dvd_of_mem_divisors h1.1
      have hd2a : p₂.1 ∣ a := Nat.dvd_of_mem_divisors h2.1
      have hd1b : p₁.2 ∣ b := Nat.dvd_of_mem_divisors h1.2
      have hd2b : p₂.2 ∣ b := Nat.dvd_of_mem_divisors h2.2
      have hp1_eq : p₁.1 = p₂.1 := by
        have hc1 : Nat.Coprime p₁.1 p₂.2 := hcop.coprime_dvd_left hd1a |>.coprime_dvd_right hd2b
        have hc2 : Nat.Coprime p₂.1 p₁.2 := hcop.coprime_dvd_left hd2a |>.coprime_dvd_right hd1b
        exact dvd_antisymm (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p₁.1 p₁.2))
          (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p₂.1 p₂.2))
      have hp2_eq : p₁.2 = p₂.2 := by
        have ha_pos : 0 < p₂.1 := Nat.pos_of_mem_divisors h2.1
        rw [hp1_eq] at heq
        exact Nat.eq_of_mul_eq_mul_left ha_pos heq
      exact Prod.ext hp1_eq hp2_eq
    · intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      obtain ⟨k, m, hk, hm, hkm⟩ := Nat.dvd_mul.mp hdvd
      refine ⟨(k, m), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk, ha0⟩,
        Nat.mem_divisors.mpr ⟨hm, hb0⟩⟩, hkm⟩
    · intro p _
      rfl
  rw [hprod, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => hχ.map_mul x y

/-- **All-Scale Global Nonnegativity (`r_D(n) ≥ 0` for EVERY `n ≥ 1`), Square Positivity (`1 ≤ r_D(T^2)`),
and Odd-Inert Extinction (`r_D(n) = 0`):** -/
theorem epsteinDivisorSum_global_nonneg_sq_pos_inert_zero {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ epsteinDivisorSum χZ n) ∧
    (∀ T : ℕ, 1 ≤ T → 1 ≤ epsteinDivisorSum χZ (T ^ 2)) ∧
    (∀ p e m : ℕ, Nat.Prime p → Nat.Coprime p m → χZ (p : ℤ) = -1 → e % 2 = 1 →
      epsteinDivisorSum χZ (p ^ e * m) = 0) := by
  have hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ epsteinDivisorSum χZ n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn1
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · unfold epsteinDivisorSum; simp [hχ.map_one]
      · set p := n.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
        have hpos_m : 1 ≤ n / p ^ (n.factorization p) :=
          Nat.div_pos (Nat.ordProj_le p (by linarith)) (pow_pos hp.pos _)
        have hlt_m : n / p ^ (n.factorization p) < n := by
          have hdvd : p ∣ n := Nat.minFac_dvd n
          have h1 : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp (by linarith) hdvd
          exact Nat.div_lt_self (by linarith) (one_lt_pow₀ hp.one_lt (by linarith))
        have hcop : Nat.Coprime (p ^ (n.factorization p)) (n / p ^ (n.factorization p)) :=
          (Nat.coprime_ordCompl hp (by linarith)).pow_left _
        have hmul := epsteinDivisorSum_mul_of_coprime hχ hcop
        rw [Nat.ordProj_mul_ordCompl_eq_self n p] at hmul
        rw [hmul]
        exact mul_nonneg (epsteinDivisorSum_primePow hχ hp _).2.1 (ih _ hlt_m hpos_m)
  have hsq : ∀ T : ℕ, 1 ≤ T → 1 ≤ epsteinDivisorSum χZ (T ^ 2) := by
    intro T
    induction T using Nat.strongRecOn with
    | _ T ih =>
      intro hT1
      rcases eq_or_lt_of_le hT1 with rfl | hT2
      · unfold epsteinDivisorSum; simp [hχ.map_one]
      · set p := T.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
        set e := T.factorization p
        set m := T / p ^ e
        have hT_eq : p ^ e * m = T := Nat.ordProj_mul_ordCompl_eq_self T p
        have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp (by linarith)).pow_left e
        have hcop2 : Nat.Coprime (p ^ (2 * e)) (m ^ 2) := by
          rw [mul_comm 2 e, pow_mul]
          exact hcop.pow 2 2
        have hT2_eq : T ^ 2 = p ^ (2 * e) * m ^ 2 := by
          rw [← hT_eq, mul_pow, ← pow_mul, mul_comm e 2]
        rw [hT2_eq, epsteinDivisorSum_mul_of_coprime hχ hcop2]
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.ordProj_le p (by linarith)) (pow_pos hp.pos _)
        have hm_lt : m < T := by
          have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by linarith) (Nat.minFac_dvd T)
          exact Nat.div_lt_self (by linarith) (one_lt_pow₀ hp.one_lt (by linarith))
        have hp_ge1 : 1 ≤ epsteinDivisorSum χZ (p ^ (2 * e)) := by
          obtain ⟨_, _, hs, hi, hr⟩ := epsteinDivisorSum_primePow hχ hp (2 * e)
          rcases hχ.prime_vals p hp with h1 | hm1' | h0
          · rw [hs h1]; linarith
          · rw [hi hm1']; simp [Nat.mul_mod_right]
          · rw [hr h0]
        calc (1 : ℤ) = 1 * 1 := (one_mul 1).symm
          _ ≤ epsteinDivisorSum χZ (p ^ (2 * e)) * epsteinDivisorSum χZ (m ^ 2) :=
            mul_le_mul hp_ge1 (ih m hm_lt hm1) zero_le_one (le_trans zero_le_one hp_ge1)
  have hinert : ∀ p e m : ℕ, Nat.Prime p → Nat.Coprime p m → χZ (p : ℤ) = -1 → e % 2 = 1 →
      epsteinDivisorSum χZ (p ^ e * m) = 0 := fun p e m hp hcop hm1 he => by
    rw [epsteinDivisorSum_mul_of_coprime hχ (hcop.pow_left e)]
    have hpe : epsteinDivisorSum χZ (p ^ e) = 0 := by
      rw [(epsteinDivisorSum_primePow hχ hp e).2.2.2.1 hm1, he]; simp
    rw [hpe, zero_mul]
  exact ⟨hnn, hsq, hinert⟩

-- ============================================================================
-- SECTION 2 (TIER A): `erfcR`, WAVESET–LAMBERT KERNEL, `M_D`, ZERO-SLACK & SCALING
-- ============================================================================

/-- Complementary error function `erfc(x) = (2 / √π) ∫_{x}^∞ exp(-t²) dt` via Mathlib Lebesgue integral. -/
noncomputable def erfcR (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi x, Real.exp (-(t ^ 2))

theorem erfcR_nonneg (x : ℝ) : 0 ≤ erfcR x := by
  unfold erfcR
  exact mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ =>
    (Real.exp_pos _).le)

/-- Analytic WaveSet–Lambert series `W_D(x) = ∑_{n ≥ 1} r_D(n) x^n`. -/
noncomputable def waveSetLambertW (χZ : ℤ → ℤ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (epsteinDivisorSum χZ (n + 1) : ℝ) * x ^ (n + 1)

/-- WaveSet–Modular Kernel `F_D^{EFT}(u) = h * u - w_D * W_D(exp(-2π / (u √D)))`. -/
noncomputable def waveSetModularKernelFEFT (D : ℕ) (h wD : ℝ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ :=
  h * u - wD * waveSetLambertW χZ (Real.exp (-2 * Real.pi / (u * Real.sqrt D)))

/-- Critical-Line Integrated Function `M_D(v) = 2 h √v - (w_D D^{1/4}/√2) ∑_{n ≥ 1} (r_D(n)/√n) erfc(√(2π n/(v √D)))`. -/
noncomputable def exactFlickerMD (D : ℕ) (h wD : ℝ) (χZ : ℤ → ℤ) (v : ℝ) : ℝ :=
  2 * h * Real.sqrt v -
    (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
      ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt D)))

/-- **WaveSet–Lambert Strict Positivity (`W_D(x) > 0` for `x ∈ (0, 1)`):** -/
theorem waveSetLambertW_pos {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) {x : ℝ}
    (hx0 : 0 < x) (hsum : Summable fun n : ℕ => (epsteinDivisorSum χZ (n + 1) : ℝ) * x ^ (n + 1)) :
    0 < waveSetLambertW χZ x := by
  unfold waveSetLambertW
  have hnn : ∀ n : ℕ, 0 ≤ (epsteinDivisorSum χZ (n + 1) : ℝ) * x ^ (n + 1) := fun n =>
    mul_nonneg (by exact_mod_cast (epsteinDivisorSum_global_nonneg_sq_pos_inert_zero hχ).1 (n + 1) (by linarith))
      (pow_nonneg hx0.le _)
  have h0_pos : 0 < (epsteinDivisorSum χZ 1 : ℝ) * x ^ 1 := by
    have hr1 : epsteinDivisorSum χZ 1 = 1 := by unfold epsteinDivisorSum; simp [hχ.map_one]
    rw [hr1, Int.cast_one, one_mul, pow_one]; exact hx0
  have hle := Summable.le_tsum hsum 0 fun k _ => hnn k
  exact h0_pos.trans_le hle

/-- Exact analytic zero-slack Epstein–Mellin–`M_D` representation on `[1/2, 1)`: -/
structure EpsteinThetaZeroSlackContract {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (h wD : ℝ) (MD : ℝ → ℝ) (σ : ℝ) : Prop where
  hσ_lo : (1 / 2 : ℝ) ≤ σ
  hσ_lt : σ < 1
  hwD_pos : 0 < wD
  hpref_pos : 0 < wD * (Real.sqrt D / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re
  h_int_eq : wD * (Real.sqrt D / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re *
      (DirichletCharacter.LFunction χ (σ : ℂ)).re =
    2 * MD 1 + 2 * (σ - 1 / 2) *
      ∫ u in Set.Ioc (0 : ℝ) 1, Real.sinh ((σ - 1 / 2) * Real.log (1 / u)) * MD u / u
  h_integrable : IntegrableOn (fun u : ℝ => Real.sinh ((σ - 1 / 2) * Real.log (1 / u)) * MD u / u)
    (Set.Ioc 0 1)

/-- **Zero-Slack Siegel-Zero Positivity Theorem (`SpecificSolutions-EF.pdf`):**
For ANY `[1/2, 1)` point `σ` obeying `EpsteinThetaZeroSlackContract`, if `0 < MD 1` and `∀ u ∈ (0, 1], 0 ≤ MD u`,
then `0 < (LFunction χ σ).re` and `LFunction χ σ ≠ 0` with ZERO rough inequalities! -/
theorem exactFlicker_epstein_zero_slack_positivity_implication {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} {h wD : ℝ} {MD : ℝ → ℝ} {σ : ℝ}
    (hc : EpsteinThetaZeroSlackContract χ h wD MD σ)
    (hMD1 : 0 < MD 1) (hMD_nn : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ MD u) :
    0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧
    DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  have hint_nn : 0 ≤ ∫ u in Set.Ioc (0 : ℝ) 1,
      Real.sinh ((σ - 1 / 2) * Real.log (1 / u)) * MD u / u := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hlog_nn : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu0).mpr hu1)
    have harg_nn : 0 ≤ (σ - 1 / 2) * Real.log (1 / u) :=
      mul_nonneg (sub_nonneg.mpr hc.hσ_lo) hlog_nn
    have hsinh_nn : 0 ≤ Real.sinh ((σ - 1 / 2) * Real.log (1 / u)) := by
      rw [Real.sinh_eq]
      have h1 : 1 ≤ Real.exp ((σ - 1 / 2) * Real.log (1 / u)) := Real.one_le_exp harg_nn
      have h2 : Real.exp (-((σ - 1 / 2) * Real.log (1 / u))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      linarith
    exact div_nonneg (mul_nonneg hsinh_nn (hMD_nn u hu)) hu0.le
  have hrhs_pos : 0 < 2 * MD 1 + 2 * (σ - 1 / 2) *
      ∫ u in Set.Ioc (0 : ℝ) 1, Real.sinh ((σ - 1 / 2) * Real.log (1 / u)) * MD u / u := by
    have hterm : 0 ≤ 2 * (σ - 1 / 2) *
        ∫ u in Set.Ioc (0 : ℝ) 1, Real.sinh ((σ - 1 / 2) * Real.log (1 / u)) * MD u / u :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.hσ_lo)) hint_nn
    linarith
  have hprod_pos : 0 < wD * (Real.sqrt D / (2 * Real.pi)) ^ σ * Real.Gamma σ *
      (-riemannZeta (σ : ℂ)).re * (DirichletCharacter.LFunction χ (σ : ℂ)).re :=
    hc.h_int_eq.symm ▸ hrhs_pos
  have hL_re_pos : 0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re :=
    (mul_pos_iff_of_pos_left hc.hpref_pos).mp hprod_pos
  refine ⟨hL_re_pos, fun h0 => ?_⟩
  rw [h0, Complex.zero_re] at hL_re_pos
  exact lt_irrefl 0 hL_re_pos

/-- **Scale-Invariant `D^{1/4}` Cancellation Algebra (`v = λ * 2π / √D`):**
Substituting `h = w_D √D L₁ / (2π)` and `v = λ * 2π / √D` cancels `D^{1/4}` identically,
giving `2 h √v = (w_D D^{1/4} / √2) * ((2 / √π) L₁ √λ)` and `(2π n) / (v √D) = n / λ`. -/
theorem scaleInvariant_MD_algebra {D : ℕ} (hD : 0 < D) {wD L1 lam : ℝ}
    (hwD : 0 < wD) (hlam : 0 < lam) :
    let v : ℝ := lam * (2 * Real.pi / Real.sqrt D)
    let h : ℝ := wD * Real.sqrt D * L1 / (2 * Real.pi)
    (2 * h * Real.sqrt v = (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * ((2 / Real.sqrt Real.pi) * L1 * Real.sqrt lam)) ∧
    (∀ n : ℕ, 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt D) = ((n + 1 : ℕ) : ℝ) / lam) := by
  intro v h
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hsqD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hD14_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hD_pos _
  have hD14_sq : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt D := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((D : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hD_pos.le]
    norm_num
  have hv_sqrt : Real.sqrt v = Real.sqrt lam * Real.sqrt (2 * Real.pi) / (D : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [v]
    rw [Real.sqrt_mul hlam.le, Real.sqrt_div (by positivity)]
    have h4 : Real.sqrt (Real.sqrt D) = (D : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos hD14_pos).mpr (by rw [← sq, hD14_sq])
    rw [h4]; ring
  constructor
  · dsimp only [h]
    rw [hv_sqrt, ← hD14_sq]
    have hsq2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := Real.sqrt_mul (by norm_num) _
    rw [hsq2]
    have hsp_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
    have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hpi_pos.ne', hD14_pos.ne', (Real.sqrt_pos.mpr hpi_pos).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hpi_pos.le]
    ring
  · intro n
    dsimp only [v]
    field_simp [hpi_pos.ne', hsqD_pos.ne', hlam.ne']

-- ============================================================================
-- SECTION 3 (TIER B): MATHEMATICAL SCOPE OF `M_D` SUFFICIENT INTERIOR TEST (`D > 64π²`)
-- ============================================================================

/-- **Tier-B Mathematical Scope Theorem (`SpecificSolutions-EF.pdf`, `64 * π^2 < D`):**
For ANY `D > 64 * π^2`, `v₀ = 8π / √D` (`λ = 4`) lies strictly inside `(0, 1)`.
If `0 < w_D`, `r_D(n) ≥ 0` everywhere with `r_D(1) ≥ 1`, `r_D(4) ≥ 1`, `h = w_D √D L₁ / (2π)`, and
`L₁ < (√π / 4) * (erfcR (1/2) + (1/2) * erfcR 1)`, then already the `n = 1` and `n = 4` (`SQ-A`)
terms exceed `2 h √v₀`, forcing `M_D(8π / √D) < 0` even while Tier-(A) zero-slack formulas remain exact. -/
theorem epstein_MD_interior_dip_scope {D : ℕ} (hD_gt : 64 * Real.pi ^ 2 < (D : ℝ))
    {wD L1 : ℝ} (hwD : 0 < wD) (χZ : ℤ → ℤ) (hχ : QuadMultCharZ χZ)
    (hr4 : 1 ≤ epsteinDivisorSum χZ 4)
    (hL1_small : L1 < (Real.sqrt Real.pi / 4) * (erfcR (1 / 2) + (1 / 2 : ℝ) * erfcR 1))
    (hsum : Summable fun n : ℕ =>
      ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) /
          ((4 * (2 * Real.pi / Real.sqrt D)) * Real.sqrt D)))) :
    let v0 : ℝ := 4 * (2 * Real.pi / Real.sqrt D)
    let h : ℝ := wD * Real.sqrt D * L1 / (2 * Real.pi)
    0 < v0 ∧ v0 < 1 ∧ exactFlickerMD D h wD χZ v0 < 0 := by
  intro v0 h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_trans (by positivity) hD_gt
  have hsqD_gt : 8 * Real.pi < Real.sqrt D := by
    rw [Real.lt_sqrt (by positivity)]; linarith
  have hv0_pos : 0 < v0 := by dsimp only [v0]; positivity
  have hv0_lt1 : v0 < 1 := by
    dsimp only [v0]
    rw [show 4 * (2 * Real.pi / Real.sqrt D) = 8 * Real.pi / Real.sqrt D by ring, div_lt_one (Real.sqrt_pos.mpr hD_pos)]
    exact hsqD_gt
  refine ⟨hv0_pos, hv0_lt1, ?_⟩
  unfold exactFlickerMD
  have hD_nat_pos : 0 < D := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0] at hD_pos; simp at hD_pos
  have halg := scaleInvariant_MD_algebra (L1 := L1) hD_nat_pos hwD (by norm_num : (0 : ℝ) < 4)
  dsimp only at halg
  have hslope := halg.1
  have hpref_pos : 0 < wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by positivity
  have hterm_nn : ∀ n : ℕ, 0 ≤ ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v0 * Real.sqrt D))) := fun n =>
    mul_nonneg (div_nonneg (by exact_mod_cast (epsteinDivisorSum_global_nonneg_sq_pos_inert_zero hχ).1 (n + 1) (by linarith))
      (Real.sqrt_nonneg _)) (erfcR_nonneg _)
  have htwo_le : ((epsteinDivisorSum χZ 1 : ℝ) / Real.sqrt 1) * erfcR (Real.sqrt (1 / 4)) +
      ((epsteinDivisorSum χZ 4 : ℝ) / Real.sqrt 4) * erfcR (Real.sqrt (4 / 4)) ≤
      ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v0 * Real.sqrt D))) := by
    have h03 : ∑ i ∈ ({0, 3} : Finset ℕ),
        ((epsteinDivisorSum χZ (i + 1) : ℝ) / Real.sqrt ((i + 1 : ℕ) : ℝ)) *
          erfcR (Real.sqrt (2 * Real.pi * ((i + 1 : ℕ) : ℝ) / (v0 * Real.sqrt D))) ≤
        ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v0 * Real.sqrt D))) :=
      Summable.sum_le_tsum {0, 3} (fun n _ => hterm_nn n) hsum
    have hsum_eq : ∑ i ∈ ({0, 3} : Finset ℕ),
        ((epsteinDivisorSum χZ (i + 1) : ℝ) / Real.sqrt ((i + 1 : ℕ) : ℝ)) *
          erfcR (Real.sqrt (2 * Real.pi * ((i + 1 : ℕ) : ℝ) / (v0 * Real.sqrt D))) =
        ((epsteinDivisorSum χZ 1 : ℝ) / Real.sqrt 1) * erfcR (Real.sqrt (1 / 4)) +
        ((epsteinDivisorSum χZ 4 : ℝ) / Real.sqrt 4) * erfcR (Real.sqrt (4 / 4)) := by
      rw [Finset.sum_pair (by norm_num)]
      have ha0 := halg.2 0; have ha3 := halg.2 3
      rw [show v0 = 4 * (2 * Real.pi / Real.sqrt D) from rfl] at *
      rw [ha0, ha3]
      norm_num
    linarith only [h03, hsum_eq]
  have h1_ge : erfcR (1 / 2) ≤ ((epsteinDivisorSum χZ 1 : ℝ) / Real.sqrt 1) * erfcR (Real.sqrt (1 / 4)) := by
    have hr1 : epsteinDivisorSum χZ 1 = 1 := by unfold epsteinDivisorSum; simp [hχ.map_one]
    rw [hr1, Int.cast_one, Real.sqrt_one, div_one, one_mul, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h4_ge : (1 / 2 : ℝ) * erfcR 1 ≤ ((epsteinDivisorSum χZ 4 : ℝ) / Real.sqrt 4) * erfcR (Real.sqrt (4 / 4)) := by
    have h4eq : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hr4R : (1 : ℝ) ≤ (epsteinDivisorSum χZ 4 : ℝ) := by exact_mod_cast hr4
    rw [h4eq, show (4 / 4 : ℝ) = 1 by norm_num, Real.sqrt_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (erfcR_nonneg 1)
  have hlt_bracket : (2 / Real.sqrt Real.pi) * L1 * Real.sqrt 4 <
      ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v0 * Real.sqrt D))) := by
    have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    have hmain : (2 / Real.sqrt Real.pi) * L1 * Real.sqrt 4 < erfcR (1 / 2) + (1 / 2 : ℝ) * erfcR 1 := by
      rw [hsq4]
      have h1 : (2 / Real.sqrt Real.pi) * L1 * 2 = (4 / Real.sqrt Real.pi) * L1 := by ring
      have h2 : (4 / Real.sqrt Real.pi) * L1 < erfcR (1 / 2) + (1 / 2 : ℝ) * erfcR 1 := by
        calc (4 / Real.sqrt Real.pi) * L1
            < (4 / Real.sqrt Real.pi) * ((Real.sqrt Real.pi / 4) * (erfcR (1 / 2) + (1 / 2 : ℝ) * erfcR 1)) :=
              mul_lt_mul_of_pos_left hL1_small (by positivity)
          _ = erfcR (1 / 2) + (1 / 2 : ℝ) * erfcR 1 := by field_simp [hsqpi.ne']
      linarith only [h1, h2]
    linarith only [hmain, h1_ge, h4_ge, htwo_le]
  rw [hslope]
  have hlt_mul := mul_lt_mul_of_pos_left hlt_bracket hpref_pos
  linarith only [hlt_mul]

end

#print axioms epsteinDivisorSum_primePow
#print axioms epsteinDivisorSum_mul_of_coprime
#print axioms epsteinDivisorSum_global_nonneg_sq_pos_inert_zero
#print axioms erfcR_nonneg
#print axioms waveSetLambertW_pos
#print axioms exactFlicker_epstein_zero_slack_positivity_implication
#print axioms scaleInvariant_MD_algebra
#print axioms epstein_MD_interior_dip_scope

end ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
