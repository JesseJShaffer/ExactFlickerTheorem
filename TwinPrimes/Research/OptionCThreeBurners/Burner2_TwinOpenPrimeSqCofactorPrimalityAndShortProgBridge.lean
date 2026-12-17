import TwinPrimes.Research.OptionCThreeBurners.Burner2_TwinRaisedCutoffAndAnchoredTwoRayWindowBridge
import Goldbach.Research.LegendreFirstOwner.LegendreClearShellCubeRootAndShortProgIpBridge

set_option autoImplicit false

/-!
# Neon Path 08 (`v3.77.0`) · Burner 3 (Twin Primes) — Open Consecutive-Prime-Square `(p₁², p₂²)` Automatic `b`-Rough Cofactor Primality, Mod-6 Progression Parameterization, Pure-`P-2` Bilinear Partition & Short-Progression Anchored/2-Ray Receiver

Pure discrete `ℕ` / `ℤ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` non-constructive syntax).

Promotes the verified Phase-1 Twin Primes discoveries from
`V377_GoldbachTwinCubeRootShortProgLab/receipt_probe2_twin_v377.json`
(`163/163` open consecutive-prime-square windows `(p_n², p_{n+1}²)` for `17 ≤ p_n ≤ 1,009` exact,
`35,672/35,672` prime cofactors, `0` cross-arm hits, `0` underestimates, `3.40×–4.22×` tightening
vs. blind `W_13`, `0` control false positives):
  1. **Open Consecutive-Prime-Square Automatic `b`-Rough Cofactor Primality
     (`twin_openPrimeSq_cofactor_bRough_prime`, `twin_openPrimeSq_arm_composite_semiprime`):**
     For consecutive primes `p₁ < p₂` at cube-root cutoff `p₂² < (b + 1)³`, every `b`-rough
     composite arm `y ∈ {x, x + 2}` inside `(p₁², p₂²)` has unique least prime owner
     `q = y.minFac ∈ (b, p₁]` and automatically prime cofactor `u = y / q > q`.
  2. **Exact Mod-6 Cofactor Progression Parameterization & Cross-Arm `#052` Zero Crosstalk
     (`twin_arm5_cofactor_mod6`, `twin_arm3_cofactor_mod6`, `twin_openPrimeSq_cross_arm_minFac_ne`):**
     For every prime `q ≥ 5`, `(q * u) % 6 = 5 ↔ u % 6 = (5 * q) % 6` on the `R5` arm and
     `(q * u) % 6 = 1 ↔ u % 6 = q % 6` on the `R7` arm, while `x.minFac ≠ (x + 2).minFac` and
     `chiLPF x q * chiLPF (x + 2) q = 0` identically on `twinOpenPrimeSqCarrier`.
  3. **Disjoint `#052` Pure-`P-2` Bilinear Semiprime Partition on `(p₁², p₂²)`
     (`twin_openPrimeSq_comp_card_eq_sum_minFac_slices`,
     `twin_openPrimeSq_pure_bilinear_twin_floor`):**
     Partitions both composite arm sets into disjoint prime-cofactor slices over
     `q ∈ (Icc (b + 1) p₁).filter Prime`, yielding
     `M - ∑ |Cof₅(q)| - ∑ |Cof₃(q)| = π₅ + π₃ - M ≤ π_twin`.
  4. **Sound Anchored Sub-Wheel + Pure-`ℕ` 2-Ray Bonferroni Short-Progression Receiver
     (`twin_openPrimeSq_slice_anchored_and_bonf2_ub`,
     `twin_openPrimeSq_leftSlice_anchored_and_bonf2_ub`,
     `twin_openPrimeSq_rightSlice_anchored_and_bonf2_ub`,
     `twin_openPrimeSq_shortProg_certified_floor`,
     `exists_twinPrime_in_openPrimeSq_of_shortProg_headroom`).**
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

section

variable {P₅ P₃ : ℕ → Prop} [DecidablePred P₅] [DecidablePred P₃]

-- ============================================================================
-- Section 1: Open Consecutive-Prime-Square Automatic `b`-Rough Cofactor Primality
-- ============================================================================

private lemma twinOpen_mem_props {p₁ p₂ b x : ℕ} (hb : 1 ≤ b)
    (hx : x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b) :
    2 ≤ x ∧ p₁ ^ 2 < x ∧ x + 2 < p₂ ^ 2 ∧ x % 12 = 5 ∧
      (∀ r ∈ x.primeFactors, b < r) ∧ (∀ r ∈ (x + 2).primeFactors, b < r) ∧
      (∀ r ∈ x.primeFactors, P₅ r) ∧ (∀ r ∈ (x + 2).primeFactors, P₃ r) := by
  obtain ⟨hx_bi, hlo, hhi⟩ := mem_filter.mp hx
  unfold twinBilateralCarrier at hx_bi
  obtain ⟨hx4, hacc3⟩ := mem_filter.mp hx_bi
  obtain ⟨hx3, hacc5⟩ := mem_filter.mp hx4
  obtain ⟨hx2, hr3⟩ := mem_filter.mp hx3
  obtain ⟨hx1, hr5⟩ := mem_filter.mp hx2
  obtain ⟨hIcc, hmod⟩ := mem_filter.mp hx1
  obtain ⟨hlo_b, _⟩ := mem_Icc.mp hIcc
  exact ⟨by linarith, hlo, hhi, hmod, hr5, hr3, hacc5, hacc3⟩

/-- **Open Consecutive-Prime-Square Automatic `b`-Rough Cofactor Primality:**
for consecutive primes `p₁ < p₂` at cube-root cutoff `p₂² < (b + 1)³`, ANY `b`-rough integer `y`
strictly inside `(p₁², p₂²)` and ANY prime divisor `q ∣ y` with `1 < y / q` has:
  1. `(y / q).Prime` (automatic cofactor primality), and
  2. `q = y.minFac → q < y / q` (strict ordering between owner `q` and prime cofactor `u`). -/
theorem twin_openPrimeSq_cofactor_bRough_prime {p₁ p₂ b y q : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hlo : p₁ ^ 2 < y) (hhi : y < p₂ ^ 2) (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hrough : ∀ r ∈ y.primeFactors, b < r)
    (hqp : q.Prime) (hqd : q ∣ y) (hu1 : 1 < y / q) :
    (y / q).Prime ∧ (q = y.minFac → q < y / q) := by
  have _ := hb
  set u := y / q
  have hy_pos : 0 < y := lt_of_le_of_lt (Nat.zero_le _) hlo
  have hy0 : y ≠ 0 := hy_pos.ne'
  have hmul : q * u = y := Nat.mul_div_cancel' hqd
  have hqmem : q ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hy0⟩
  have hqb : b + 1 ≤ q := Nat.succ_le_of_lt (hrough q hqmem)
  have hu_prime : u.Prime := by
    by_contra hnp
    set r := u.minFac
    have hrp : r.Prime := Nat.minFac_prime hu1.ne'
    have hrd_u : r ∣ u := Nat.minFac_dvd u
    have hrd_y : r ∣ y := by
      rw [← hmul]
      exact dvd_mul_of_dvd_right hrd_u q
    have hrmem : r ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrd_y, hy0⟩
    have hrb : b + 1 ≤ r := Nat.succ_le_of_lt (hrough r hrmem)
    have hr2_le : r * r ≤ u := by
      rw [← sq]
      exact Nat.minFac_sq_le_self (by linarith) hnp
    have hcube : (b + 1) ^ 3 ≤ y := by
      calc (b + 1) ^ 3 = (b + 1) * ((b + 1) * (b + 1)) := by ring
        _ ≤ q * (r * r) := Nat.mul_le_mul hqb (Nat.mul_le_mul hrb hrb)
        _ ≤ q * u := Nat.mul_le_mul_left q hr2_le
        _ = y := hmul
    linarith
  refine ⟨hu_prime, fun hmin => ?_⟩
  have hu_dvd : u ∣ y := ⟨q, hmul.symm.trans (mul_comm q u)⟩
  have hle : q ≤ u := hmin ▸ Nat.minFac_le_of_dvd hu_prime.two_le hu_dvd
  have hsqf : Squarefree y :=
    openPrimeSq_arm_squarefree_of_cubeRoot hconsec hlo hhi hpow3 hrough
  have hne : q ≠ u := by
    intro heq
    have hqq : q * q ∣ y := ⟨1, by rw [mul_one, ← hmul, ← heq]⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hsqf) q hqp hqq
  exact lt_of_le_of_ne hle hne

private lemma openPrimeSq_single_arm_composite_semiprime {p₁ p₂ b y : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hy2 : 2 ≤ y) (hlo : p₁ ^ 2 < y) (hhi : y < p₂ ^ 2) (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hrough : ∀ r ∈ y.primeFactors, b < r) (hnp : ¬ y.Prime) :
    let q := y.minFac
    let u := y / q
    q.Prime ∧ b < q ∧ q ≤ p₁ ∧ u.Prime ∧ q < u ∧ q * u = y := by
  intro q u
  have hqp : q.Prime := Nat.minFac_prime (by linarith)
  have hqd : q ∣ y := Nat.minFac_dvd y
  have hmul : q * u = y := Nat.mul_div_cancel' hqd
  have hqmem : q ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, by linarith⟩
  have hqgt : b < q := hrough q hqmem
  have hu1 : 1 < u := by
    by_contra hle
    have hu_le1 : u ≤ 1 := Nat.le_of_not_lt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu_le1 with hu0 | hu1'
    · rw [hu0, mul_zero] at hmul; linarith
    · rw [hu1', mul_one] at hmul; exact hnp (hmul ▸ hqp)
  obtain ⟨hu_prime, hq_lt_u⟩ :=
    twin_openPrimeSq_cofactor_bRough_prime hb hconsec hlo hhi hpow3 hrough hqp hqd hu1
  have hlt_u : q < u := hq_lt_u rfl
  have hq_lt_p2 : q < p₂ := by
    by_contra hge
    have hp2_le : p₂ ≤ q := Nat.le_of_not_lt hge
    have hp2_sq : p₂ ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hp2_le 2
    have hq_sq_lt : q ^ 2 < y := by
      have : q * q < q * u := Nat.mul_lt_mul_of_pos_left hlt_u hqp.pos
      rw [sq]
      linarith
    linarith
  have hq_le_p1 : q ≤ p₁ := by
    by_contra hgt
    have hp1_lt : p₁ < q := Nat.lt_of_not_ge hgt
    have hp2_le : p₂ ≤ q := hconsec q hqp hp1_lt
    linarith
  exact ⟨hqp, hqgt, hq_le_p1, hu_prime, hlt_u, hmul⟩

/-- **Bilateral Open Consecutive-Prime-Square Composite Semiprime Decomposition:**
for EVERY `x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b` (`1 ≤ b`, `p₂² < (b + 1)³`), if EITHER
arm `y ∈ {x, x + 2}` is composite, its unique `#052` owner `q = y.minFac` satisfies
`q.Prime ∧ b < q ∧ q ≤ p₁ ∧ (y / q).Prime ∧ q < y / q ∧ q * (y / q) = y`! -/
theorem twin_openPrimeSq_arm_composite_semiprime {p₁ p₂ b x : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hx : x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b) :
    (¬ x.Prime →
      let q := x.minFac
      let u := x / q
      q.Prime ∧ b < q ∧ q ≤ p₁ ∧ u.Prime ∧ q < u ∧ q * u = x) ∧
    (¬ (x + 2).Prime →
      let q := (x + 2).minFac
      let u := (x + 2) / q
      q.Prime ∧ b < q ∧ q ≤ p₁ ∧ u.Prime ∧ q < u ∧ q * u = x + 2) := by
  obtain ⟨hx2, hlo, hhi, _, hr5, hr3, _, _⟩ := twinOpen_mem_props hb hx
  exact ⟨fun hnp =>
      openPrimeSq_single_arm_composite_semiprime hb hconsec hx2 hlo (by linarith) hpow3 hr5 hnp,
    fun hnp =>
      openPrimeSq_single_arm_composite_semiprime hb hconsec (by linarith) (by linarith) hhi hpow3
        hr3 hnp⟩

-- ============================================================================
-- Section 2: Exact Mod-6 Cofactor Parameterization & Cross-Arm Zero Crosstalk
-- ============================================================================

private lemma lt_six_cases {n : ℕ} (h : n < 6) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | _ + 6 => exfalso; linarith

private lemma prime_ge_five_mod6 {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  rcases lt_six_cases (Nat.mod_lt q (by norm_num : 0 < 6)) with h0 | h1 | h2 | h3 | h4 | h5
  · have hd : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 6) (Nat.dvd_of_mod_eq_zero h0)
    have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
    linarith
  · exact Or.inl h1
  · have hd : 2 ∣ q := ⟨3 * (q / 6) + 1, by have := Nat.div_add_mod q 6; linarith⟩
    have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
    linarith
  · have hd : 3 ∣ q := ⟨2 * (q / 6) + 1, by have := Nat.div_add_mod q 6; linarith⟩
    have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    linarith
  · have hd : 2 ∣ q := ⟨3 * (q / 6) + 2, by have := Nat.div_add_mod q 6; linarith⟩
    have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
    linarith
  · exact Or.inr h5

private lemma mod6_mul_eq_iff {q u r : ℕ} (hsq : (q * q) % 6 = 1) (hr : r < 6) :
    (q * u) % 6 = r ↔ u % 6 = (r * q) % 6 := by
  constructor
  · intro h
    have h1 : (q * (q * u)) % 6 = (q * r) % 6 := by
      rw [Nat.mul_mod q (q * u), h, Nat.mul_mod q r, Nat.mod_eq_of_lt hr]
    have h2 : (q * (q * u)) % 6 = u % 6 := by
      rw [← mul_assoc, Nat.mul_mod, hsq, one_mul, Nat.mod_mod]
    rw [← h2, h1, mul_comm q r]
  · intro h
    have h1 : (q * u) % 6 = (q * (r * q)) % 6 := by
      rw [Nat.mul_mod, h, ← Nat.mul_mod]
    have h2 : (q * (r * q)) % 6 = r % 6 := by
      have heq : q * (r * q) = (q * q) * r := by ring
      rw [heq, Nat.mul_mod, hsq, one_mul, Nat.mod_mod]
    rw [h1, h2, Nat.mod_eq_of_lt hr]

/-- **Exact Mod-6 Cofactor Progression Parameterization on `R5` Arm (`x ≡ 5 mod 6`):**
for every prime `q ≥ 5`, `(q * u) % 6 = 5 ↔ u % 6 = (5 * q) % 6`! -/
theorem twin_arm5_cofactor_mod6 {q u : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (q * u) % 6 = 5 ↔ u % 6 = (5 * q) % 6 := by
  have hsq : (q * q) % 6 = 1 := by
    rw [Nat.mul_mod]
    rcases prime_ge_five_mod6 hq hq5 with h | h <;> rw [h]
  exact mod6_mul_eq_iff hsq (by norm_num : 5 < 6)

/-- **Exact Mod-6 Cofactor Progression Parameterization on `R7` Arm (`x + 2 ≡ 1 mod 6`):**
for every prime `q ≥ 5`, `(q * u) % 6 = 1 ↔ u % 6 = q % 6`! -/
theorem twin_arm3_cofactor_mod6 {q u : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (q * u) % 6 = 1 ↔ u % 6 = q % 6 := by
  have hsq : (q * q) % 6 = 1 := by
    rw [Nat.mul_mod]
    rcases prime_ge_five_mod6 hq hq5 with h | h <;> rw [h]
  have h := mod6_mul_eq_iff (u := u) hsq (by norm_num : 1 < 6)
  simpa only [one_mul] using h

/-- **Open-Window Cross-Arm `#052` Zero Crosstalk:**
for every `x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b` (`1 ≤ b`), `x` and `x + 2` are coprime,
have distinct least prime factors `x.minFac ≠ (x + 2).minFac`, and satisfy
`chiLPF x q * chiLPF (x + 2) q = 0` for every `q : ℕ` (in particular every prime `q > 2`)! -/
theorem twin_openPrimeSq_cross_arm_minFac_ne {p₁ p₂ b x : ℕ} (hb : 1 ≤ b)
    (hx : x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b) :
    Nat.Coprime x (x + 2) ∧ x.minFac ≠ (x + 2).minFac ∧
      ∀ q : ℕ, chiLPF x q * chiLPF (x + 2) q = 0 := by
  have hx_bi : x ∈ twinBilateralCarrier P₅ P₃ (p₂ ^ 2) b := (mem_filter.mp hx).1
  obtain ⟨hcop, hne⟩ := twin_cross_arm_coprime_minFac_ne hb hx_bi
  exact ⟨hcop, hne, fun q => twin_cross_arm_lpf_zero_crosstalk hb hx_bi q⟩

-- ============================================================================
-- Section 3: Disjoint `#052` Pure-`P-2` Bilinear Semiprime Partition on `(p₁², p₂²)`
-- ============================================================================

/-- Composite `R5` (left-arm) subset of `twinOpenPrimeSqCarrier`. -/
def twinOpenCompLeft (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (p₁ p₂ b : ℕ) : Finset ℕ :=
  (twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).filter fun x => ¬ x.Prime

/-- Composite `R7` (right-arm) subset of `twinOpenPrimeSqCarrier`. -/
def twinOpenCompRight (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (p₁ p₂ b : ℕ) : Finset ℕ :=
  (twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).filter fun x => ¬ (x + 2).Prime

/-- `#052` least-prime-owner slice of left-arm composites with `x.minFac = q`. -/
def twinOpenSliceLeft (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (p₁ p₂ b q : ℕ) : Finset ℕ :=
  (twinOpenCompLeft P₅ P₃ p₁ p₂ b).filter fun x => x.minFac = q

/-- `#052` least-prime-owner slice of right-arm composites with `(x + 2).minFac = q`. -/
def twinOpenSliceRight (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (p₁ p₂ b q : ℕ) : Finset ℕ :=
  (twinOpenCompRight P₅ P₃ p₁ p₂ b).filter fun x => (x + 2).minFac = q

/-- Left-arm prime-cofactor slice inside `Finset.Icc (q + 1) (p₂ ^ 2 / q)`:
cofactors `u` whose product `q * u` belongs to `twinOpenSliceLeft ... q`. -/
def twinOpenCofactorSliceLeft (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (p₁ p₂ b q : ℕ) : Finset ℕ :=
  (Finset.Icc (q + 1) (p₂ ^ 2 / q)).filter fun u =>
    q * u ∈ twinOpenSliceLeft P₅ P₃ p₁ p₂ b q

/-- Right-arm prime-cofactor slice inside `Finset.Icc (q + 1) (p₂ ^ 2 / q)`:
cofactors `u` whose shifted partner `q * u - 2` belongs to `twinOpenSliceRight ... q`. -/
def twinOpenCofactorSliceRight (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (p₁ p₂ b q : ℕ) : Finset ℕ :=
  (Finset.Icc (q + 1) (p₂ ^ 2 / q)).filter fun u =>
    2 ≤ q * u ∧ q * u - 2 ∈ twinOpenSliceRight P₅ P₃ p₁ p₂ b q

private lemma prime_ge_five_of_dvd_mod6_one_or_five {q y : ℕ}
    (hq : q.Prime) (hd : q ∣ y) (hmod : y % 6 = 1 ∨ y % 6 = 5) : 5 ≤ q := by
  have hnot2 : ¬ 2 ∣ y := by
    intro h2
    have h2m : y % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    have h26 : y % 2 = (y % 6) % 2 := (Nat.mod_mod_of_dvd y (by norm_num : 2 ∣ 6)).symm
    rcases hmod with h | h <;> rw [h] at h26 <;> norm_num at h26 <;> linarith
  have hnot3 : ¬ 3 ∣ y := by
    intro h3
    have h3m : y % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
    have h36 : y % 3 = (y % 6) % 3 := (Nat.mod_mod_of_dvd y (by norm_num : 3 ∣ 6)).symm
    rcases hmod with h | h <;> rw [h] at h36 <;> norm_num at h36 <;> linarith
  by_contra hlt
  have hlt6 : q < 6 := lt_of_lt_of_le (Nat.lt_of_not_ge hlt) (by norm_num)
  rcases lt_six_cases hlt6 with h0 | h1 | h2 | h3 | h4 | h5
  · exact hq.ne_zero h0
  · exact hq.ne_one h1
  · exact hnot2 (h2 ▸ hd)
  · exact hnot3 (h3 ▸ hd)
  · rw [h4] at hq; norm_num at hq
  · linarith

/-- Every cofactor `u ∈ twinOpenCofactorSliceLeft ... q` is prime, lies in the exact mod-6
progression `u % 6 = (5 * q) % 6`, and avoids every prime divisor `r ≤ b` on BOTH `u` and
`q * u + 2`. -/
theorem twin_openPrimeSq_cofactorLeft_mem_props {p₁ p₂ b q u : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hu : u ∈ twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q) :
    q.Prime ∧ 5 ≤ q ∧ b < q ∧ q ≤ p₁ ∧ u.Prime ∧ q < u ∧
      u % 6 = (5 * q) % 6 ∧
      (∀ r : ℕ, r.Prime → r ≤ b → ¬ r ∣ u ∧ ¬ r ∣ (q * u + 2)) := by
  obtain ⟨_, hmem_slice⟩ := mem_filter.mp hu
  obtain ⟨hmem_comp, hmin⟩ := mem_filter.mp hmem_slice
  obtain ⟨hmem_car, hnp⟩ := mem_filter.mp hmem_comp
  obtain ⟨_, hlo, _, hmod12, hr5, hr3, _, _⟩ := twinOpen_mem_props hb hmem_car
  obtain ⟨hqp, hqb, hqp1, hu_p, hq_lt, hmul⟩ :=
    (twin_openPrimeSq_arm_composite_semiprime hb hconsec hpow3 hmem_car).1 hnp
  rw [hmin] at hqp hqb hqp1 hu_p hq_lt hmul
  have hu_eq : q * u / q = u := Nat.mul_div_right u hqp.pos
  rw [hu_eq] at hu_p hq_lt
  have hmod6 : (q * u) % 6 = 5 := by
    rw [← Nat.mod_mod_of_dvd (q * u) (by norm_num : 6 ∣ 12), hmod12]
  have hq5 : 5 ≤ q := prime_ge_five_of_dvd_mod6_one_or_five hqp (dvd_mul_right q u) (Or.inr hmod6)
  have hu_mod6 : u % 6 = (5 * q) % 6 := (twin_arm5_cofactor_mod6 hqp hq5).mp hmod6
  have hrough_both : ∀ r : ℕ, r.Prime → r ≤ b → ¬ r ∣ u ∧ ¬ r ∣ (q * u + 2) := by
    intro r hrp hrb
    refine ⟨fun hru => ?_, fun hrp2 => ?_⟩
    · have hry : r ∣ q * u := dvd_mul_of_dvd_right hru q
      have hrmem : r ∈ (q * u).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hry, by linarith [Nat.zero_le (p₁ ^ 2)]⟩
      linarith [hr5 r hrmem]
    · have hrmem : r ∈ (q * u + 2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hrp2, by linarith⟩
      linarith [hr3 r hrmem]
  exact ⟨hqp, hq5, hqb, hqp1, hu_p, hq_lt, hu_mod6, hrough_both⟩

/-- Every cofactor `u ∈ twinOpenCofactorSliceRight ... q` is prime, lies in the exact mod-6
progression `u % 6 = q % 6`, satisfies `2 ≤ q * u`, and avoids every prime divisor `r ≤ b` on
BOTH `u` and `q * u - 2`. -/
theorem twin_openPrimeSq_cofactorRight_mem_props {p₁ p₂ b q u : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hu : u ∈ twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q) :
    q.Prime ∧ 5 ≤ q ∧ b < q ∧ q ≤ p₁ ∧ u.Prime ∧ q < u ∧ 2 ≤ q * u ∧
      u % 6 = q % 6 ∧
      (∀ r : ℕ, r.Prime → r ≤ b → ¬ r ∣ u ∧ ¬ r ∣ (q * u - 2)) := by
  obtain ⟨_, h2le, hmem_slice⟩ := mem_filter.mp hu
  obtain ⟨hmem_comp, hmin⟩ := mem_filter.mp hmem_slice
  obtain ⟨hmem_car, hnp⟩ := mem_filter.mp hmem_comp
  have hadd2 : q * u - 2 + 2 = q * u := Nat.sub_add_cancel h2le
  obtain ⟨hx2, _, _, hmod12, hr5, hr3, _, _⟩ := twinOpen_mem_props hb hmem_car
  obtain ⟨hqp, hqb, hqp1, hu_p, hq_lt, hmul⟩ :=
    (twin_openPrimeSq_arm_composite_semiprime hb hconsec hpow3 hmem_car).2 hnp
  rw [hmin] at hqp hqb hqp1 hu_p hq_lt hmul
  rw [hadd2] at hu_p hq_lt hmul
  have hu_eq : q * u / q = u := Nat.mul_div_right u hqp.pos
  rw [hu_eq] at hu_p hq_lt
  have hmod6_x : (q * u - 2) % 6 = 5 := by
    rw [← Nat.mod_mod_of_dvd (q * u - 2) (by norm_num : 6 ∣ 12), hmod12]
  have hmod6 : (q * u) % 6 = 1 := by
    rw [← hadd2, Nat.add_mod, hmod6_x]
  have hq5 : 5 ≤ q := prime_ge_five_of_dvd_mod6_one_or_five hqp (dvd_mul_right q u) (Or.inl hmod6)
  have hu_mod6 : u % 6 = q % 6 := (twin_arm3_cofactor_mod6 hqp hq5).mp hmod6
  have hrough_both : ∀ r : ℕ, r.Prime → r ≤ b → ¬ r ∣ u ∧ ¬ r ∣ (q * u - 2) := by
    intro r hrp hrb
    refine ⟨fun hru => ?_, fun hrm2 => ?_⟩
    · have hry : r ∣ q * u := dvd_mul_of_dvd_right hru q
      have hrmem : r ∈ (q * u).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hry, by linarith⟩
      rw [hadd2] at hr3
      linarith [hr3 r hrmem]
    · have hrmem : r ∈ (q * u - 2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hrm2, by linarith⟩
      linarith [hr5 r hrmem]
  exact ⟨hqp, hq5, hqb, hqp1, hu_p, hq_lt, h2le, hu_mod6, hrough_both⟩

/-- **Exact `#052` Disjoint-Owner Cofactor Partition on `(p₁², p₂²)`:**
both composite arm sets partition bijectively into disjoint prime-cofactor slices over
`q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime`! -/
theorem twin_openPrimeSq_comp_card_eq_sum_minFac_slices
    (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] {p₁ p₂ b : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3) :
    (twinOpenCompLeft P₅ P₃ p₁ p₂ b).card =
      ∑ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime,
        (twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card ∧
    (twinOpenCompRight P₅ P₃ p₁ p₂ b).card =
      ∑ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime,
        (twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card := by
  set Q := (Finset.Icc (b + 1) p₁).filter Nat.Prime
  constructor
  · have hfib : (twinOpenCompLeft P₅ P₃ p₁ p₂ b).card =
        ∑ q ∈ Q, (twinOpenSliceLeft P₅ P₃ p₁ p₂ b q).card := by
      refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
      obtain ⟨hx_car, hnp⟩ := mem_filter.mp hx
      obtain ⟨hqp, hqb, hqp1, _, _, _⟩ :=
        (twin_openPrimeSq_arm_composite_semiprime hb hconsec hpow3 hx_car).1 hnp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hqb, hqp1⟩, hqp⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q.Prime := (mem_filter.mp hq).2
    symm
    refine Finset.card_nbij (fun u => q * u) ?_ ?_ ?_
    · intro u hu
      exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hu)).2
    · intro u₁ _ u₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hqp.pos heq
    · intro x hx
      obtain ⟨hx_comp, hmin⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨hx_car, hnp⟩ := mem_filter.mp hx_comp
      obtain ⟨_, _, hhi, _, _, _, _, _⟩ := twinOpen_mem_props hb hx_car
      obtain ⟨_, _, _, _, hq_lt, hmul⟩ :=
        (twin_openPrimeSq_arm_composite_semiprime hb hconsec hpow3 hx_car).1 hnp
      rw [hmin] at hq_lt hmul
      refine ⟨x / q, mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hq_lt, ?_⟩, ?_⟩),
        hmul⟩
      · exact (Nat.le_div_iff_mul_le hqp.pos).mpr (by rw [mul_comm, hmul]; linarith)
      · rw [hmul]; exact mem_coe.mp hx
  · have hfib : (twinOpenCompRight P₅ P₃ p₁ p₂ b).card =
        ∑ q ∈ Q, (twinOpenSliceRight P₅ P₃ p₁ p₂ b q).card := by
      refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
      obtain ⟨hx_car, hnp⟩ := mem_filter.mp hx
      obtain ⟨hqp, hqb, hqp1, _, _, _⟩ :=
        (twin_openPrimeSq_arm_composite_semiprime hb hconsec hpow3 hx_car).2 hnp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hqb, hqp1⟩, hqp⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q.Prime := (mem_filter.mp hq).2
    symm
    refine Finset.card_nbij (fun u => q * u - 2) ?_ ?_ ?_
    · intro u hu
      exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hu)).2.2
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := (mem_filter.mp (mem_coe.mp hu₁)).2.1
      have h2 := (mem_filter.mp (mem_coe.mp hu₂)).2.1
      have hmul_eq : q * u₁ = q * u₂ := by
        have := congrArg (· + 2) heq
        rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
      exact Nat.eq_of_mul_eq_mul_left hqp.pos hmul_eq
    · intro x hx
      obtain ⟨hx_comp, hmin⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨hx_car, hnp⟩ := mem_filter.mp hx_comp
      obtain ⟨_, _, hhi, _, _, _, _, _⟩ := twinOpen_mem_props hb hx_car
      obtain ⟨_, _, _, _, hq_lt, hmul⟩ :=
        (twin_openPrimeSq_arm_composite_semiprime hb hconsec hpow3 hx_car).2 hnp
      rw [hmin] at hq_lt hmul
      have hsub : q * ((x + 2) / q) - 2 = x := by rw [hmul]; exact Nat.add_sub_cancel x 2
      refine ⟨(x + 2) / q, mem_coe.mpr (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hq_lt, ?_⟩, by rw [hmul]; exact Nat.le_add_left 2 x, ?_⟩),
        hsub⟩
      · exact (Nat.le_div_iff_mul_le hqp.pos).mpr (by rw [mul_comm, hmul]; linarith)
      · rw [hsub]; exact mem_coe.mp hx

/-- **HEADLINE — Pure-`P-2` Bilinear Semiprime Twin Floor on `(p₁², p₂²)`:**
subtracting BOTH exact `#052` prime-cofactor slice sums over `q ∈ (b, p₁]` from `M` recovers
`π₅ + π₃ - M ≤ π_twin` identically (zero prime powers, zero triprimes, zero cross-arm overlap)! -/
theorem twin_openPrimeSq_pure_bilinear_twin_floor
    (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] {p₁ p₂ b : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3) :
    let S := twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b
    let Q := (Finset.Icc (b + 1) p₁).filter Nat.Prime
    (S.card : ℤ) -
      (∑ q ∈ Q, ((twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card : ℤ)) -
      (∑ q ∈ Q, ((twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card : ℤ)) =
        ((S.filter fun x => x.Prime).card : ℤ) +
        ((S.filter fun x => (x + 2).Prime).card : ℤ) - (S.card : ℤ) ∧
    (S.card : ℤ) -
      (∑ q ∈ Q, ((twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card : ℤ)) -
      (∑ q ∈ Q, ((twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card : ℤ)) ≤
        ((S.filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by
  intro S Q
  obtain ⟨hleft_eq, hright_eq⟩ :=
    twin_openPrimeSq_comp_card_eq_sum_minFac_slices P₅ P₃ hb hconsec hpow3
  have hpart5 : (S.filter fun x => x.Prime).card + (twinOpenCompLeft P₅ P₃ p₁ p₂ b).card = S.card := by
    unfold twinOpenCompLeft
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ S, (if x.Prime then 1 else 0) + (if ¬ x.Prime then 1 else 0) = 1 := by
      intro x _; by_cases h : x.Prime <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hpart3 : (S.filter fun x => (x + 2).Prime).card + (twinOpenCompRight P₅ P₃ p₁ p₂ b).card =
      S.card := by
    unfold twinOpenCompRight
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ S, (if (x + 2).Prime then 1 else 0) + (if ¬ (x + 2).Prime then 1 else 0) = 1 := by
      intro x _; by_cases h : (x + 2).Prime <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum5 : ∑ q ∈ Q, ((twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card : ℤ) =
      (S.card : ℤ) - ((S.filter fun x => x.Prime).card : ℤ) := by
    have hnat : (∑ q ∈ Q, (twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card) =
        (twinOpenCompLeft P₅ P₃ p₁ p₂ b).card := hleft_eq.symm
    have hz : (∑ q ∈ Q, ((twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card : ℤ)) =
        ((twinOpenCompLeft P₅ P₃ p₁ p₂ b).card : ℤ) := by
      exact_mod_cast hnat
    have hpz : ((S.filter fun x => x.Prime).card : ℤ) +
        ((twinOpenCompLeft P₅ P₃ p₁ p₂ b).card : ℤ) = (S.card : ℤ) := by
      exact_mod_cast hpart5
    linarith
  have hsum3 : ∑ q ∈ Q, ((twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card : ℤ) =
      (S.card : ℤ) - ((S.filter fun x => (x + 2).Prime).card : ℤ) := by
    have hnat : (∑ q ∈ Q, (twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card) =
        (twinOpenCompRight P₅ P₃ p₁ p₂ b).card := hright_eq.symm
    have hz : (∑ q ∈ Q, ((twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card : ℤ)) =
        ((twinOpenCompRight P₅ P₃ p₁ p₂ b).card : ℤ) := by
      exact_mod_cast hnat
    have hpz : ((S.filter fun x => (x + 2).Prime).card : ℤ) +
        ((twinOpenCompRight P₅ P₃ p₁ p₂ b).card : ℤ) = (S.card : ℤ) := by
      exact_mod_cast hpart3
    linarith
  obtain ⟨hid_pure, hle_pure⟩ :=
    twin_openPrimeSq_cubeRoot_pure_zero_correction_identity P₅ P₃ hb hconsec hpow3
  exact ⟨by linarith, by linarith⟩

-- ============================================================================
-- Section 4: Sound Anchored Sub-Wheel & Pure-`ℕ` 2-Ray Bonferroni Short-Progression Receiver
-- ============================================================================

/-- Concrete canonical mod-6 progression cover: for ANY set `S_cof` lying inside `[u_lo, u_hi]`
whose elements all have residue `r < 6` mod `6`, setting `u₀ := u_lo + (r + 6 - u_lo % 6) % 6`
and `K := if u₀ ≤ u_hi then (u_hi - u₀) / 6 + 1 else 0` gives `u₀ % 6 = r` and covers every
`u ∈ S_cof` in `[u₀, u₀ + 6 * K)`. -/
theorem twin_openPrimeSq_mod6_progression_cover {S_cof : Finset ℕ} {u_lo u_hi r : ℕ}
    (hr : r < 6) (hbounds : ∀ u ∈ S_cof, u_lo ≤ u ∧ u ≤ u_hi ∧ u % 6 = r) :
    let u₀ := u_lo + (r + 6 - u_lo % 6) % 6
    let K := if u₀ ≤ u_hi then (u_hi - u₀) / 6 + 1 else 0
    u_lo ≤ u₀ ∧ u₀ % 6 = r ∧ ∀ u ∈ S_cof, u₀ ≤ u ∧ u < u₀ + 6 * K := by
  intro u₀ K
  have hmlt : u_lo % 6 < 6 := Nat.mod_lt u_lo (by norm_num)
  have hu0_ge : u_lo ≤ u₀ := Nat.le_add_right _ _
  have hu0_mod : u₀ % 6 = r := by
    have hsub_add : u_lo % 6 + (r + 6 - u_lo % 6) = r + 6 :=
      Nat.add_sub_cancel' (by linarith)
    have hdiv := Nat.div_add_mod u_lo 6
    have hmod_eq : (u_lo + (r + 6 - u_lo % 6) % 6) % 6 = (u_lo + (r + 6 - u_lo % 6)) % 6 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum_eq : u_lo + (r + 6 - u_lo % 6) = 6 * (u_lo / 6 + 1) + r := by linarith
    rw [show u₀ = u_lo + (r + 6 - u_lo % 6) % 6 from rfl, hmod_eq, hsum_eq,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  refine ⟨hu0_ge, hu0_mod, fun u hu => ?_⟩
  obtain ⟨hlo, hhi, hrm⟩ := hbounds u hu
  have hu0_le_u : u₀ ≤ u := by
    by_contra hlt
    have hu_lt : u < u₀ := Nat.lt_of_not_ge hlt
    have hd_lt : u₀ - u_lo < 6 := by
      have : u₀ - u_lo = (r + 6 - u_lo % 6) % 6 := Nat.add_sub_cancel_left _ _
      rw [this]
      exact Nat.mod_lt _ (by norm_num)
    have hdiff_pos : 0 < u₀ - u := Nat.sub_pos_of_lt hu_lt
    have hdiff_lt6 : u₀ - u < 6 := by
      have : u₀ - u ≤ u₀ - u_lo := Nat.sub_le_sub_left hlo u₀
      linarith
    have hdiv_u := Nat.div_add_mod u 6
    have hdiv_u0 := Nat.div_add_mod u₀ 6
    have h6dvd : 6 * (u₀ / 6 - u / 6) = u₀ - u := by
      have hq_le : u / 6 ≤ u₀ / 6 := Nat.div_le_div_right hu_lt.le
      have hq_sub : u₀ / 6 - u / 6 + u / 6 = u₀ / 6 := Nat.sub_add_cancel hq_le
      have hsub_u : u₀ - u + u = u₀ := Nat.sub_add_cancel hu_lt.le
      rw [hrm] at hdiv_u
      rw [hu0_mod] at hdiv_u0
      nlinarith
    have hq_pos : 0 < u₀ / 6 - u / 6 := by
      by_contra h0
      have hz : u₀ / 6 - u / 6 = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
      rw [hz, mul_zero] at h6dvd
      linarith
    have : 6 ≤ u₀ - u := by
      have := Nat.mul_le_mul_left 6 hq_pos
      linarith
    linarith
  have hu0_le_hi : u₀ ≤ u_hi := le_trans hu0_le_u hhi
  have hK : K = (u_hi - u₀) / 6 + 1 := by simp only [K, hu0_le_hi, ↓reduceIte]
  have hhi_lt : u < u₀ + 6 * K := by
    rw [hK]
    have hdiv := Nat.div_add_mod (u_hi - u₀) 6
    have hmod_lt : (u_hi - u₀) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hsub : u_hi - u₀ + u₀ = u_hi := Nat.sub_add_cancel hu0_le_hi
    linarith
  exact ⟨hu0_le_u, hhi_lt⟩

/-- **Sound Anchored Sub-Wheel + Pure-`ℕ` 2-Ray Bonferroni Bound on Any Mod-6 Cofactor Slice:**
directly wires `anchored_subwheel_telescope_le`, `periodic_filter_card_range_bounds`, AND
`bonferroni_twoRay_card_le` into a single pure-`ℕ` `min` ceiling! -/
theorem twin_openPrimeSq_slice_anchored_and_bonf2_ub
    {S_cof A Q_ext : Finset ℕ} {u₀ K W W_sub : ℕ}
    (P P_sub : ℕ → Prop) [DecidablePred P] [DecidablePred P_sub] (B : ℕ → Finset ℕ)
    (hW : 0 < W) (hWsub : 0 < W_sub)
    (hper : ∀ t, P (t + W) ↔ P t) (hper_sub : ∀ t, P_sub (t + W_sub) ↔ P_sub t)
    (himp : ∀ t, P t → P_sub t)
    (hmod : ∀ u ∈ S_cof, u % 6 = u₀ % 6 ∧ u₀ ≤ u ∧ u < u₀ + 6 * K)
    (hP : ∀ t ∈ Finset.range K, u₀ + 6 * t ∈ S_cof → P t)
    (hA : ∀ t ∈ Finset.range K, u₀ + 6 * t ∈ S_cof → t ∈ A)
    (hB : ∀ t ∈ Finset.range K, u₀ + 6 * t ∈ S_cof → ∀ r ∈ Q_ext, t ∉ B r) :
    let ρ := ((Finset.range W).filter P).card
    let ρ_sub := ((Finset.range W_sub).filter P_sub).card
    let ub_anch := (K / W) * ρ + min (((K % W) / W_sub) * ρ_sub + min ((K % W) % W_sub) ρ_sub) ρ
    let ub_sub := (K / W_sub) * ρ_sub + min (K % W_sub) ρ_sub
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    S_cof.card ≤ min ub_anch (min ub_sub ub_bonf2) := by
  intro ρ ρ_sub ub_anch ub_sub ub_bonf2
  set T_hit := (Finset.range K).filter fun t => u₀ + 6 * t ∈ S_cof
  have hcard_eq : S_cof.card = T_hit.card := by
    symm
    refine Finset.card_nbij (fun t => u₀ + 6 * t) ?_ ?_ ?_
    · intro t ht
      exact mem_coe.mpr (mem_filter.mp (mem_coe.mp ht)).2
    · intro t₁ _ t₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6) (Nat.add_left_cancel heq)
    · intro u hu
      obtain ⟨humod, hlo, hhi⟩ := hmod u (mem_coe.mp hu)
      have hdiv_u := Nat.div_add_mod u 6
      have hdiv_u0 := Nat.div_add_mod u₀ 6
      have hq_le : u₀ / 6 ≤ u / 6 := Nat.div_le_div_right hlo
      have hmul_sub : 6 * (u / 6 - u₀ / 6) = u - u₀ := by
        have hq_add : u / 6 - u₀ / 6 + u₀ / 6 = u / 6 := Nat.sub_add_cancel hq_le
        have hu_add : u - u₀ + u₀ = u := Nat.sub_add_cancel hlo
        rw [humod] at hdiv_u
        nlinarith
      set t := u / 6 - u₀ / 6
      have ht_eq : u₀ + 6 * t = u := by
        rw [hmul_sub, Nat.add_sub_cancel' hlo]
      have ht_lt : t < K := by
        by_contra hge
        have hKle : K ≤ t := Nat.le_of_not_lt hge
        have := Nat.mul_le_mul_left 6 hKle
        linarith
      refine ⟨t, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ht_lt, ?_⟩), ht_eq⟩
      rw [ht_eq]; exact mem_coe.mp hu
  have hsub_P : T_hit ⊆ (Finset.range K).filter P := by
    intro t ht
    obtain ⟨htR, hts⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨htR, hP t htR hts⟩
  have hsub_Psub : T_hit ⊆ (Finset.range K).filter P_sub := by
    intro t ht
    obtain ⟨htR, hts⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨htR, himp t (hP t htR hts)⟩
  have hsub_Bonf : T_hit ⊆ A.filter fun t => ∀ r ∈ Q_ext, t ∉ B r := by
    intro t ht
    obtain ⟨htR, hts⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hA t htR hts, hB t htR hts⟩
  have h1 : T_hit.card ≤ ub_anch :=
    (Finset.card_le_card hsub_P).trans
      (anchored_subwheel_telescope_le P P_sub hW hWsub hper hper_sub himp K)
  have h2 : T_hit.card ≤ ub_sub :=
    (Finset.card_le_card hsub_Psub).trans
      (periodic_filter_card_range_bounds P_sub hWsub hper_sub K).2
  have h3 : T_hit.card ≤ ub_bonf2 := by
    have hbonf := bonferroni_twoRay_card_le A Q_ext B
    have hle := Nat.add_le_add_right (Finset.card_le_card hsub_Bonf) (∑ r ∈ Q_ext, (A ∩ B r).card)
    exact Nat.le_sub_of_add_le (hle.trans hbonf)
  rw [hcard_eq]
  exact le_min h1 (le_min h2 h3)

/-- Concrete `#052` bilateral ray survival predicate on the `R5` cofactor progression `u₀ + 6 * t`. -/
def twinLeftRaySurvives (q u₀ : ℕ) (R : Finset ℕ) (t : ℕ) : Prop :=
  ∀ r ∈ R, ¬ r ∣ (u₀ + 6 * t) ∧ ¬ r ∣ (q * (u₀ + 6 * t) + 2)

instance instDecidablePredTwinLeftRaySurvives (q u₀ : ℕ) (R : Finset ℕ) :
    DecidablePred (twinLeftRaySurvives q u₀ R) :=
  fun _ => Finset.decidableDforallFinset

/-- Concrete `#052` bilateral ray survival predicate on the `R7` cofactor progression `u₀ + 6 * t`. -/
def twinRightRaySurvives (q u₀ : ℕ) (R : Finset ℕ) (t : ℕ) : Prop :=
  ∀ r ∈ R, ¬ r ∣ (u₀ + 6 * t) ∧ ¬ r ∣ (q * (u₀ + 6 * t) - 2)

instance instDecidablePredTwinRightRaySurvives (q u₀ : ℕ) (R : Finset ℕ) :
    DecidablePred (twinRightRaySurvives q u₀ R) :=
  fun _ => Finset.decidableDforallFinset

/-- Concrete `#052` bilateral ray strike set on `A` for the `R5` cofactor progression. -/
def twinLeftRayStrike (q u₀ : ℕ) (A : Finset ℕ) (r : ℕ) : Finset ℕ :=
  A.filter fun t => r ∣ (u₀ + 6 * t) ∨ r ∣ (q * (u₀ + 6 * t) + 2)

/-- Concrete `#052` bilateral ray strike set on `A` for the `R7` cofactor progression. -/
def twinRightRayStrike (q u₀ : ℕ) (A : Finset ℕ) (r : ℕ) : Finset ℕ :=
  A.filter fun t => r ∣ (u₀ + 6 * t) ∨ r ∣ (q * (u₀ + 6 * t) - 2)

private lemma twinLeftRaySurvives_periodic {q u₀ W : ℕ} {R : Finset ℕ}
    (hW_dvd : ∀ r ∈ R, r ∣ W) (t : ℕ) :
    twinLeftRaySurvives q u₀ R (t + W) ↔ twinLeftRaySurvives q u₀ R t := by
  unfold twinLeftRaySurvives
  refine forall₂_congr fun r hr => ?_
  have hrW : r ∣ W := hW_dvd r hr
  have h1 : u₀ + 6 * (t + W) = (u₀ + 6 * t) + 6 * W := by ring
  have h2 : q * (u₀ + 6 * (t + W)) + 2 = (q * (u₀ + 6 * t) + 2) + (6 * q) * W := by ring
  rw [h2, h1, Nat.dvd_add_left (dvd_mul_of_dvd_right hrW 6),
    Nat.dvd_add_left (dvd_mul_of_dvd_right hrW (6 * q))]

private lemma twinRightRaySurvives_periodic {q u₀ W : ℕ} {R : Finset ℕ}
    (h2le : 2 ≤ q * u₀) (hW_dvd : ∀ r ∈ R, r ∣ W) (t : ℕ) :
    twinRightRaySurvives q u₀ R (t + W) ↔ twinRightRaySurvives q u₀ R t := by
  unfold twinRightRaySurvives
  refine forall₂_congr fun r hr => ?_
  have hrW : r ∣ W := hW_dvd r hr
  have h1 : u₀ + 6 * (t + W) = (u₀ + 6 * t) + 6 * W := by ring
  have hle_t : 2 ≤ q * (u₀ + 6 * t) := le_trans h2le (Nat.mul_le_mul_left q (Nat.le_add_right _ _))
  have h2 : q * (u₀ + 6 * (t + W)) - 2 = (q * (u₀ + 6 * t) - 2) + (6 * q) * W := by
    have hmul : q * (u₀ + 6 * (t + W)) = q * (u₀ + 6 * t) + (6 * q) * W := by ring
    rw [hmul, Nat.sub_add_comm hle_t]
  rw [h2, h1, Nat.dvd_add_left (dvd_mul_of_dvd_right hrW 6),
    Nat.dvd_add_left (dvd_mul_of_dvd_right hrW (6 * q))]

/-- **Concrete `R5` Left-Arm Short-Progression Anchored Sub-Wheel + 2-Ray Bonferroni Bound:**
for EVERY prime `q ∈ (b, p₁]` and ANY sub-wheel/wheel/2-Ray prime banks `R_sub ⊆ R_wheel`, `Q_ext`
below `b`, bounds `(twinOpenCofactorSliceLeft ... q).card` unconditionally by the `min` of the
anchored sub-wheel telescope, periodic sub-wheel ceiling, and pure-`ℕ` 2-Ray Bonferroni! -/
theorem twin_openPrimeSq_leftSlice_anchored_and_bonf2_ub
    {p₁ p₂ b q u₀ K W W_sub : ℕ} {R_sub R_wheel Q_ext : Finset ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hW : 0 < W) (hWsub : 0 < W_sub)
    (hRsub : R_sub ⊆ R_wheel)
    (hRw_b : ∀ r ∈ R_wheel, r.Prime ∧ r ≤ b)
    (hQ_b : ∀ r ∈ Q_ext, r.Prime ∧ r ≤ b)
    (hW_dvd : ∀ r ∈ R_wheel, r ∣ W) (hWsub_dvd : ∀ r ∈ R_sub, r ∣ W_sub)
    (hu₀_mod : u₀ % 6 = (5 * q) % 6)
    (hcov : ∀ u ∈ twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q, u₀ ≤ u ∧ u < u₀ + 6 * K) :
    let P := twinLeftRaySurvives q u₀ R_wheel
    let P_sub := twinLeftRaySurvives q u₀ R_sub
    let A := (Finset.range K).filter P_sub
    let B := twinLeftRayStrike q u₀ A
    let ρ := ((Finset.range W).filter P).card
    let ρ_sub := ((Finset.range W_sub).filter P_sub).card
    let ub_anch := (K / W) * ρ + min (((K % W) / W_sub) * ρ_sub + min ((K % W) % W_sub) ρ_sub) ρ
    let ub_sub := (K / W_sub) * ρ_sub + min (K % W_sub) ρ_sub
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    (twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card ≤ min ub_anch (min ub_sub ub_bonf2) := by
  intro P P_sub A B
  refine twin_openPrimeSq_slice_anchored_and_bonf2_ub (u₀ := u₀) P P_sub B hW hWsub
    (twinLeftRaySurvives_periodic hW_dvd) (twinLeftRaySurvives_periodic hWsub_dvd)
    (fun t hPt r hr => hPt r (hRsub hr)) ?_ ?_ ?_ ?_
  · intro u hu
    have hprop := twin_openPrimeSq_cofactorLeft_mem_props hb hconsec hpow3 hu
    obtain ⟨hlo, hhi⟩ := hcov u hu
    exact ⟨hprop.2.2.2.2.2.2.1.trans hu₀_mod.symm, hlo, hhi⟩
  · intro t _ hmem r hr
    have hprop := twin_openPrimeSq_cofactorLeft_mem_props hb hconsec hpow3 hmem
    obtain ⟨hrp, hrb⟩ := hRw_b r hr
    exact hprop.2.2.2.2.2.2.2 r hrp hrb
  · intro t htR hmem
    refine mem_filter.mpr ⟨htR, fun r hr => ?_⟩
    have hprop := twin_openPrimeSq_cofactorLeft_mem_props hb hconsec hpow3 hmem
    obtain ⟨hrp, hrb⟩ := hRw_b r (hRsub hr)
    exact hprop.2.2.2.2.2.2.2 r hrp hrb
  · intro t _ hmem r hr hstrike
    have hprop := twin_openPrimeSq_cofactorLeft_mem_props hb hconsec hpow3 hmem
    obtain ⟨hrp, hrb⟩ := hQ_b r hr
    obtain ⟨hnot1, hnot2⟩ := hprop.2.2.2.2.2.2.2 r hrp hrb
    rcases (mem_filter.mp hstrike).2 with h1 | h2
    · exact hnot1 h1
    · exact hnot2 h2

/-- **Concrete `R7` Right-Arm Short-Progression Anchored Sub-Wheel + 2-Ray Bonferroni Bound:**
for EVERY prime `q ∈ (b, p₁]` and ANY sub-wheel/wheel/2-Ray prime banks `R_sub ⊆ R_wheel`, `Q_ext`
below `b`, bounds `(twinOpenCofactorSliceRight ... q).card` unconditionally by the `min` of the
anchored sub-wheel telescope, periodic sub-wheel ceiling, and pure-`ℕ` 2-Ray Bonferroni! -/
theorem twin_openPrimeSq_rightSlice_anchored_and_bonf2_ub
    {p₁ p₂ b q u₀ K W W_sub : ℕ} {R_sub R_wheel Q_ext : Finset ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hW : 0 < W) (hWsub : 0 < W_sub)
    (h2le : 2 ≤ q * u₀)
    (hRsub : R_sub ⊆ R_wheel)
    (hRw_b : ∀ r ∈ R_wheel, r.Prime ∧ r ≤ b)
    (hQ_b : ∀ r ∈ Q_ext, r.Prime ∧ r ≤ b)
    (hW_dvd : ∀ r ∈ R_wheel, r ∣ W) (hWsub_dvd : ∀ r ∈ R_sub, r ∣ W_sub)
    (hu₀_mod : u₀ % 6 = q % 6)
    (hcov : ∀ u ∈ twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q, u₀ ≤ u ∧ u < u₀ + 6 * K) :
    let P := twinRightRaySurvives q u₀ R_wheel
    let P_sub := twinRightRaySurvives q u₀ R_sub
    let A := (Finset.range K).filter P_sub
    let B := twinRightRayStrike q u₀ A
    let ρ := ((Finset.range W).filter P).card
    let ρ_sub := ((Finset.range W_sub).filter P_sub).card
    let ub_anch := (K / W) * ρ + min (((K % W) / W_sub) * ρ_sub + min ((K % W) % W_sub) ρ_sub) ρ
    let ub_sub := (K / W_sub) * ρ_sub + min (K % W_sub) ρ_sub
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    (twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card ≤ min ub_anch (min ub_sub ub_bonf2) := by
  intro P P_sub A B
  refine twin_openPrimeSq_slice_anchored_and_bonf2_ub (u₀ := u₀) P P_sub B hW hWsub
    (twinRightRaySurvives_periodic h2le hW_dvd) (twinRightRaySurvives_periodic h2le hWsub_dvd)
    (fun t hPt r hr => hPt r (hRsub hr)) ?_ ?_ ?_ ?_
  · intro u hu
    have hprop := twin_openPrimeSq_cofactorRight_mem_props hb hconsec hpow3 hu
    obtain ⟨hlo, hhi⟩ := hcov u hu
    exact ⟨hprop.2.2.2.2.2.2.2.1.trans hu₀_mod.symm, hlo, hhi⟩
  · intro t _ hmem r hr
    have hprop := twin_openPrimeSq_cofactorRight_mem_props hb hconsec hpow3 hmem
    obtain ⟨hrp, hrb⟩ := hRw_b r hr
    exact hprop.2.2.2.2.2.2.2.2 r hrp hrb
  · intro t htR hmem
    refine mem_filter.mpr ⟨htR, fun r hr => ?_⟩
    have hprop := twin_openPrimeSq_cofactorRight_mem_props hb hconsec hpow3 hmem
    obtain ⟨hrp, hrb⟩ := hRw_b r (hRsub hr)
    exact hprop.2.2.2.2.2.2.2.2 r hrp hrb
  · intro t _ hmem r hr hstrike
    have hprop := twin_openPrimeSq_cofactorRight_mem_props hb hconsec hpow3 hmem
    obtain ⟨hrp, hrb⟩ := hQ_b r hr
    obtain ⟨hnot1, hnot2⟩ := hprop.2.2.2.2.2.2.2.2 r hrp hrb
    rcases (mem_filter.mp hstrike).2 with h1 | h2
    · exact hnot1 h1
    · exact hnot2 h2

/-- **Certified Short-Progression Open-Window Twin Floor:**
given ANY per-prime sound upper bounds `ub₅, ub₃ : ℕ → ℕ` on the left and right prime-cofactor
slices over `q ∈ (Icc (b + 1) p₁).filter Prime`, proves unconditionally:
`M_open - ∑ q, (ub₅ q + ub₃ q) ≤ π_twin((p₁², p₂²))`! -/
theorem twin_openPrimeSq_shortProg_certified_floor
    (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] {p₁ p₂ b : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (ub₅ ub₃ : ℕ → ℕ)
    (hub5 : ∀ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime,
      (twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card ≤ ub₅ q)
    (hub3 : ∀ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime,
      (twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card ≤ ub₃ q) :
    let S := twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b
    let Q := (Finset.Icc (b + 1) p₁).filter Nat.Prime
    (S.card : ℤ) - ∑ q ∈ Q, ((ub₅ q : ℤ) + (ub₃ q : ℤ)) ≤
      ((S.filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by
  intro S Q
  have hfloor := (twin_openPrimeSq_pure_bilinear_twin_floor P₅ P₃ hb hconsec hpow3).2
  have hle5 : ∑ q ∈ Q, ((twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card : ℤ) ≤
      ∑ q ∈ Q, (ub₅ q : ℤ) :=
    Finset.sum_le_sum fun q hq => by exact_mod_cast hub5 q hq
  have hle3 : ∑ q ∈ Q, ((twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card : ℤ) ≤
      ∑ q ∈ Q, (ub₃ q : ℤ) :=
    Finset.sum_le_sum fun q hq => by exact_mod_cast hub3 q hq
  rw [Finset.sum_add_distrib]
  linarith

/-- **Open Consecutive-Prime-Square Short-Progression Twin Prime Receiver:**
whenever `∑ q ∈ (b, p₁], (ub₅ q + ub₃ q) < M_open` for ANY sound slice upper bounds `ub₅, ub₃`,
extracts an explicit Twin Prime pair `x.Prime ∧ (x + 2).Prime` strictly inside `(p₁², p₂²)`! -/
theorem exists_twinPrime_in_openPrimeSq_of_shortProg_headroom
    (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] {p₁ p₂ b : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (ub₅ ub₃ : ℕ → ℕ)
    (hub5 : ∀ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime,
      (twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card ≤ ub₅ q)
    (hub3 : ∀ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime,
      (twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card ≤ ub₃ q)
    (hhead : ∑ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime, (ub₅ q + ub₃ q) <
      (twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).card) :
    ∃ x, p₁ ^ 2 < x ∧ x + 2 < p₂ ^ 2 ∧ x.Prime ∧ (x + 2).Prime := by
  have hfloor :=
    twin_openPrimeSq_shortProg_certified_floor P₅ P₃ hb hconsec hpow3 ub₅ ub₃ hub5 hub3
  have hheadZ : ∑ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime, ((ub₅ q : ℤ) + (ub₃ q : ℤ)) <
      ((twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).card : ℤ) := by
    exact_mod_cast hhead
  have hposZ : (0 : ℤ) <
      (((twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).filter
        fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by
    linarith
  have hpos : 0 < ((twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).filter
      fun x => x.Prime ∧ (x + 2).Prime).card := by
    exact_mod_cast hposZ
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hx_car, h5, h3⟩ := mem_filter.mp hx
  obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hx_car
  exact ⟨x, hlo, hhi, h5, h3⟩

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
