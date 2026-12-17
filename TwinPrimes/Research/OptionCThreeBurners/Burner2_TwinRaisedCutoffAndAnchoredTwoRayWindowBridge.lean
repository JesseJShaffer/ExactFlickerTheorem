import TwinPrimes.Research.OptionCThreeBurners.Burner2_TwinBilateralLPFAndLocalizedTwoRayBonfBridge

set_option autoImplicit false

/-!
# Neon Path 06 (`v3.74.0`) · Option 1B — Burner 2 (Twin Primes): Open Consecutive-Prime-Square `(p₁², p₂²)` Complete Zero-Power / Zero-Triprime Extinction & Anchored/2-Ray Dominance

Pure discrete `ℕ` / `ℤ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` `Classical.` syntax).

Promotes the verified Phase-1 Twin Primes discoveries from
`V374_ThreeBurnerRaisedCutoffAndTunedBaseLab/probe2_twin_localized_prime_square_window_and_anchored_bonf2.py`
(`163/163` open consecutive-prime-square windows `(p_n², p_{n+1}²)` across `17 ≤ p_n ≤ 1,009` up to
`U = 1,026,169` — ZERO `Q_pow`, ZERO triprimes, `100%` squarefree pure-`P-2` composites, `0` cross-arm
collisions, `0` overpays, `163/163` localized Anchored + 2-Ray Bonferroni wins cutting blind saturation
by `63.0%–81.8%`, plus `18.0×` triprime collapse on wide Twin landmarks up to `250,000`):
  1. **Wide Cube-Root Zero-Triprime Bilateral Conservation (`twin_cubeRoot_no_triprimes`,
     `twin_bilateral_cubeRoot_exact_zero_triprimes`):**
     Whenever `1 ≤ b` and `U < (b + 1)^3`, BOTH twin arms have `ω ≤ 2`, collapsing
     `3M - C₁,₅ - C₁,₃ - Q₅ - Q₃ = π₅ + π₃ - M` identically.
  2. **Split-Band `#052` Triprime Localization with Cross-Arm Zero Crosstalk
     (`twin_triprime_minFac_in_split_band`):**
     Every triprime on either arm has its unique `#052` owner strictly in `(b, ∛U]` with cofactor `u ≥ q²`,
     and `chiLPF x q * chiLPF (x + 2) q = 0` identically.
  3. **CROWN JEWEL — Open Consecutive-Prime-Square Window `(p₁², p₂²)` Complete Extinction
     (`openPrimeSq_arm_squarefree_of_cubeRoot`, `twin_openPrimeSq_cubeRoot_zero_qpow_and_zero_triprimes`,
     `twin_openPrimeSq_cubeRoot_pure_zero_correction_identity`, `exists_twin_prime_in_openPrimeSq_of_pure_headroom`):**
     Between ANY two consecutive primes `p₁ < p₂`, inside the open window `p₁² < x` and `x + 2 < p₂²`
     at cube-root cutoff `p₂² < (b + 1)^3`:
       - **ZERO prime powers** survive on either arm (`Squarefree x ∧ Squarefree (x + 2)`, so **`Q₅ = 0` AND `Q₃ = 0`**!),
       - **ZERO triprimes** survive on either arm (`ω(x) ≤ 2 ∧ ω(x + 2) ≤ 2`!),
       - Every composite survivor on either arm is a **pure `P-2` squarefree semiprime**,
       - And the Level-1 bilateral join collapses to the **pure zero-correction identity**:
           `3 * M - C₁,₅ - C₁,₃ = π₅ + π₃ - M ≤ π_twin((p₁², p₂²))`!
  4. **Localized Anchored Sub-Wheel & Exact 2-Ray Bonferroni Dominance
     (`twin_localized_anchored_and_twoRay_dominance`).**
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open ExactSpecies.RSC_canonicalDefinitions
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

section

variable {P₅ P₃ : ℕ → Prop} [DecidablePred P₅] [DecidablePred P₃] {U b x : ℕ}

-- ============================================================================
-- Section 1: Wide Cube-Root Zero-Triprime Collapse & Split-Band Localization
-- ============================================================================

private lemma twin_arm_no_triprime_of_cubeRoot {y : ℕ} (hy2 : 2 ≤ y) (hy3 : y < (b + 1) ^ 3)
    (hrough : ∀ q ∈ y.primeFactors, b < q) :
    y.primeFactors.card ≤ 2 := by
  have hy_pos : 0 < y := by linarith
  have hb1 : 1 ≤ b + 1 := Nat.le_add_left 1 b
  have hprod_le : ∏ q ∈ y.primeFactors, q ≤ y :=
    Nat.le_of_dvd hy_pos (Nat.prod_primeFactors_dvd y)
  have hge : ∀ q ∈ y.primeFactors, b + 1 ≤ q := fun q hq => Nat.succ_le_of_lt (hrough q hq)
  have hpow_le : (b + 1) ^ y.primeFactors.card ≤ ∏ q ∈ y.primeFactors, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hge
  by_contra hgt
  have h3 : 3 ≤ y.primeFactors.card := Nat.lt_of_not_ge hgt
  have h3le : (b + 1) ^ 3 ≤ (b + 1) ^ y.primeFactors.card := Nat.pow_le_pow_right hb1 h3
  linarith

private lemma twin_carrier_bounds (hb : 1 ≤ b) (hx : x ∈ twinBilateralCarrier P₅ P₃ U b) :
    2 ≤ x ∧ x + 2 ≤ U ∧ (∀ q ∈ x.primeFactors, b < q) ∧ (∀ q ∈ (x + 2).primeFactors, b < q) := by
  unfold twinBilateralCarrier at hx
  obtain ⟨hx4, _⟩ := mem_filter.mp hx
  obtain ⟨hx3, _⟩ := mem_filter.mp hx4
  obtain ⟨hx2, hr3⟩ := mem_filter.mp hx3
  obtain ⟨hx1, hr5⟩ := mem_filter.mp hx2
  obtain ⟨hIcc, _⟩ := mem_filter.mp hx1
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hIcc
  have hx2_ge : 2 ≤ x := by linarith
  have hU_ge2 : 2 ≤ U := by
    by_contra hlt
    have hsub0 : U - 2 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hlt))
    linarith
  exact ⟨hx2_ge, Nat.add_le_of_le_sub hU_ge2 hhi, hr5, hr3⟩

/-- **Wide Cube-Root Zero-Triprime Bound on Both Twin Arms (`U < (b + 1)^3`):** -/
theorem twin_cubeRoot_no_triprimes (hb : 1 ≤ b) (hpow3 : U < (b + 1) ^ 3)
    (hx : x ∈ twinBilateralCarrier P₅ P₃ U b) :
    x.primeFactors.card ≤ 2 ∧ (x + 2).primeFactors.card ≤ 2 := by
  obtain ⟨hx2, hxU, hr5, hr3⟩ := twin_carrier_bounds hb hx
  exact ⟨twin_arm_no_triprime_of_cubeRoot hx2 (by linarith) hr5,
    twin_arm_no_triprime_of_cubeRoot (by linarith) (by linarith) hr3⟩

/-- **Exact Wide Cube-Root Bilateral Twin Conservation (`3M - C₁,₅ - C₁,₃ - Q₅ - Q₃ = π₅ + π₃ - M`):**
whenever `1 ≤ b` and `U < (b + 1)^3`, ZERO triprimes survive on either arm! -/
theorem twin_bilateral_cubeRoot_exact_zero_triprimes
    (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (hb : 1 ≤ b) (hpow3 : U < (b + 1) ^ 3) :
    3 * (twinM P₅ P₃ U b : ℤ) - (twinC1Left P₅ P₃ U b : ℤ) - (twinC1Right P₅ P₃ U b : ℤ) -
      twinQPowLeft P₅ P₃ U b - twinQPowRight P₅ P₃ U b =
      (((twinBilateralCarrier P₅ P₃ U b).filter fun x => x.Prime).card : ℤ) +
      (((twinBilateralCarrier P₅ P₃ U b).filter fun x => (x + 2).Prime).card : ℤ) -
      (twinM P₅ P₃ U b : ℤ) := by
  have hb1 : 1 ≤ b + 1 := Nat.le_add_left 1 b
  have hpow4 : U < (b + 1) ^ 4 :=
    lt_of_lt_of_le hpow3 (Nat.pow_le_pow_right hb1 (by norm_num : 3 ≤ 4))
  rw [twin_bilateral_lin_fourthRoot_exact P₅ P₃ hb hpow4]
  have he5 : (twinBilateralCarrier P₅ P₃ U b).filter (fun x => x.primeFactors.card = 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx h3
    have hle := (twin_cubeRoot_no_triprimes hb hpow3 hx).1
    linarith
  have he3 : (twinBilateralCarrier P₅ P₃ U b).filter (fun x => (x + 2).primeFactors.card = 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx h3
    have hle := (twin_cubeRoot_no_triprimes hb hpow3 hx).2
    linarith
  rw [he5, he3, Finset.card_empty]
  unfold twinM
  ring

/-- **Split-Band `#052` Triprime Localization on Either Twin Arm (`b < q ≤ ∛U`, `q² ≤ u`):** -/
theorem twin_triprime_minFac_in_split_band {y : ℕ} (hy2 : 2 ≤ y) (hyU : y ≤ U)
    (hrough : ∀ q ∈ y.primeFactors, b < q) (h3 : y.primeFactors.card = 3) :
    let q := y.minFac
    let u := y / q
    q.Prime ∧ b < q ∧ q ^ 3 ≤ U ∧ q * u = y ∧ q ^ 2 ≤ u := by
  intro q u
  have hqp : q.Prime := Nat.minFac_prime (by linarith)
  have hqmem : q ∈ y.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, Nat.minFac_dvd y, by linarith⟩
  have hqgt : b < q := hrough q hqmem
  have hmul : q * u = y := Nat.mul_div_cancel' (Nat.minFac_dvd y)
  have hq3_le_y : q ^ 3 ≤ y := by
    have hy_pos : 0 < y := by linarith
    have hprod_le : ∏ r ∈ y.primeFactors, r ≤ y :=
      Nat.le_of_dvd hy_pos (Nat.prod_primeFactors_dvd y)
    have hmin_le : ∀ r ∈ y.primeFactors, q ≤ r := fun r hr => by
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      exact Nat.minFac_le_of_dvd hrp.two_le hrd
    have hpow_le : q ^ y.primeFactors.card ≤ ∏ r ∈ y.primeFactors, r := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod hmin_le
    rw [h3] at hpow_le
    exact le_trans hpow_le hprod_le
  have hq2_le_u : q ^ 2 ≤ u := by
    have hmul_le : q * q ^ 2 ≤ q * u := by
      calc q * q ^ 2 = q ^ 3 := by ring
        _ ≤ y := hq3_le_y
        _ = q * u := hmul.symm
    exact Nat.le_of_mul_le_mul_left hmul_le hqp.pos
  exact ⟨hqp, hqgt, le_trans hq3_le_y hyU, hmul, hq2_le_u⟩

-- ============================================================================
-- Section 2: Open Consecutive-Prime-Square Window `(p₁², p₂²)` Complete Extinction
-- ============================================================================

/-- Open consecutive-prime-square Twin carrier: all `x ∈ twinBilateralCarrier P₅ P₃ (p₂ ^ 2) b`
lying strictly inside `(p₁ ^ 2, p₂ ^ 2)` (both `p₁ ^ 2 < x` and `x + 2 < p₂ ^ 2`). -/
def twinOpenPrimeSqCarrier (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (p₁ p₂ b : ℕ) : Finset ℕ :=
  (twinBilateralCarrier P₅ P₃ (p₂ ^ 2) b).filter fun x => p₁ ^ 2 < x ∧ x + 2 < p₂ ^ 2

/-- **HEADLINE 1 — Open Consecutive-Prime-Square Cube-Root Automatic Squarefreeness:**
for ANY two consecutive primes `p₁ < p₂` (`∀ q, q.Prime → p₁ < q → p₂ ≤ q`), ANY `b`-rough
integer `y` strictly inside `(p₁², p₂²)` at cube-root cutoff `p₂² < (b + 1)^3` is AUTOMATICALLY
**`Squarefree y`** (`0` prime squares because no prime sits between `p₁` and `p₂`, and `0` higher
prime-square multiples `q²·r` because `(b + 1)^3 > p₂² > y`)! -/
theorem openPrimeSq_arm_squarefree_of_cubeRoot {p₁ p₂ y : ℕ}
    (hconsec : ∀ q : ℕ, q.Prime → p₁ < q → p₂ ≤ q)
    (hlo : p₁ ^ 2 < y) (hhi : y < p₂ ^ 2)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hrough : ∀ q ∈ y.primeFactors, b < q) :
    Squarefree y := by
  have hy0 : y ≠ 0 := by intro h; rw [h] at hlo; exact Nat.not_lt_zero _ hlo
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hqp hq2
  have hqdvd : q ∣ y := dvd_trans (dvd_mul_right q q) hq2
  have hqmem : q ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hy0⟩
  have hqgt : b + 1 ≤ q := Nat.succ_le_of_lt (hrough q hqmem)
  obtain ⟨m, hm⟩ := hq2
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.le_zero.mp (Nat.le_of_not_gt hm0)
    rw [hm_eq, mul_zero] at hm
    exact hy0 hm
  by_cases hm1 : m = 1
  · rw [hm1, mul_one] at hm
    have hq2_eq : q ^ 2 = y := by rw [sq, ← hm]
    have hgt_p1 : p₁ < q := by
      by_contra hle
      have h1 : q ≤ p₁ := Nat.le_of_not_lt hle
      have hsq : q ^ 2 ≤ p₁ ^ 2 := Nat.pow_le_pow_left h1 2
      linarith
    have hge_p2 : p₂ ≤ q := hconsec q hqp hgt_p1
    have hsq2 : p₂ ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hge_p2 2
    linarith
  · have hm_ge2 : 2 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_ne hm_pos (Ne.symm hm1))
    set r := m.minFac
    have hrp : r.Prime := Nat.minFac_prime (by linarith)
    have hrdvd_m : r ∣ m := Nat.minFac_dvd m
    have hrdvd_y : r ∣ y := by
      rw [hm]; exact dvd_mul_of_dvd_right hrdvd_m (q * q)
    have hrmem : r ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrdvd_y, hy0⟩
    have hrgt : b + 1 ≤ r := Nat.succ_le_of_lt (hrough r hrmem)
    have hr_le_m : r ≤ m := Nat.le_of_dvd hm_pos hrdvd_m
    have hcub : (b + 1) ^ 3 ≤ y := by
      calc (b + 1) ^ 3 = (b + 1) * (b + 1) * (b + 1) := by ring
        _ ≤ q * q * r := Nat.mul_le_mul (Nat.mul_le_mul hqgt hqgt) hrgt
        _ ≤ q * q * m := Nat.mul_le_mul_left (q * q) hr_le_m
        _ = y := hm.symm
    linarith

/-- **HEADLINE 2 — Complete Extinction of Prime Powers (`Q₅ = Q₃ = 0`) AND Triprimes (`ω ≤ 2`)
Inside Every Open Consecutive-Prime-Square Window `(p₁², p₂²)` at Cube-Root Cutoff:**
every surviving composite on either arm is strictly a pure squarefree `P-2` semiprime! -/
theorem twin_openPrimeSq_cubeRoot_zero_qpow_and_zero_triprimes {p₁ p₂ : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ q : ℕ, q.Prime → p₁ < q → p₂ ≤ q)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hx : x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b) :
    Squarefree x ∧ Squarefree (x + 2) ∧
    annulusPowGuard P₅ x = 0 ∧ annulusPowGuard P₃ (x + 2) = 0 ∧
    x.primeFactors.card ≤ 2 ∧ (x + 2).primeFactors.card ≤ 2 ∧
    (¬ x.Prime → Squarefree x ∧ x.primeFactors.card = 2) ∧
    (¬ (x + 2).Prime → Squarefree (x + 2) ∧ (x + 2).primeFactors.card = 2) := by
  obtain ⟨hx_bi, hlo, hhi⟩ := mem_filter.mp hx
  obtain ⟨hx2, _, hr5, hr3⟩ := twin_carrier_bounds hb hx_bi
  have hsqf5 : Squarefree x :=
    openPrimeSq_arm_squarefree_of_cubeRoot hconsec hlo (by linarith) hpow3 hr5
  have hsqf3 : Squarefree (x + 2) :=
    openPrimeSq_arm_squarefree_of_cubeRoot hconsec (by linarith) hhi hpow3 hr3
  have hamp5 : x2AbsorberAmp x = 1 :=
    (x2Absorber_reconstruct_and_squarefree_iff (by linarith : 1 ≤ x)).2.2.mpr hsqf5
  have hamp3 : x2AbsorberAmp (x + 2) = 1 :=
    (x2Absorber_reconstruct_and_squarefree_iff (by linarith : 1 ≤ x + 2)).2.2.mpr hsqf3
  have hq5 : annulusPowGuard P₅ x = 0 := by
    unfold annulusPowGuard; rw [hamp5]; simp
  have hq3 : annulusPowGuard P₃ (x + 2) = 0 := by
    unfold annulusPowGuard; rw [hamp3]; simp
  have hle5 : x.primeFactors.card ≤ 2 := twin_arm_no_triprime_of_cubeRoot hx2 (by linarith) hr5
  have hle3 : (x + 2).primeFactors.card ≤ 2 :=
    twin_arm_no_triprime_of_cubeRoot (by linarith) (by linarith) hr3
  have hp2_of : ∀ {y : ℕ}, 2 ≤ y → Squarefree y → y.primeFactors.card ≤ 2 → ¬ y.Prime →
      y.primeFactors.card = 2 := by
    intro y hy2 hsqf hle hnp
    have hpos : 1 ≤ y.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by linarith))
    have hne1 : y.primeFactors.card ≠ 1 := by
      intro h1
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hpmem : p ∈ y.primeFactors := by rw [hp_eq]; exact mem_singleton_self p
      obtain ⟨hp, _, _⟩ := Nat.mem_primeFactors.mp hpmem
      have hrad : y = ∏ q ∈ y.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsqf).symm
      rw [hp_eq, prod_singleton] at hrad
      exact hnp (hrad ▸ hp)
    have hge2 : 2 ≤ y.primeFactors.card := Nat.succ_le_of_lt (lt_of_le_of_ne hpos (Ne.symm hne1))
    exact le_antisymm hle hge2
  exact ⟨hsqf5, hsqf3, hq5, hq3, hle5, hle3,
    fun hnp => ⟨hsqf5, hp2_of hx2 hsqf5 hle5 hnp⟩,
    fun hnp => ⟨hsqf3, hp2_of (by linarith) hsqf3 hle3 hnp⟩⟩

/-- **HEADLINE 3 — Pure Zero-Correction Bilateral Identity on Open Consecutive-Prime-Square Windows:**
inside `(p₁², p₂²)` at cube-root cutoff `p₂² < (b + 1)^3`, BOTH `#024` `Q_pow` terms AND BOTH
triprime defects vanish identically, giving:
  `3 * M - C₁,₅ - C₁,₃ = π₅ + π₃ - M ≤ π_twin((p₁², p₂²))`! -/
theorem twin_openPrimeSq_cubeRoot_pure_zero_correction_identity
    (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] {p₁ p₂ : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ q : ℕ, q.Prime → p₁ < q → p₂ ≤ q)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3) :
    let S := twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b
    3 * (S.card : ℤ) - (∑ x ∈ S, (splitFullCount P₅ x : ℤ)) -
        (∑ x ∈ S, (splitFullCount P₃ (x + 2) : ℤ)) =
      ((S.filter fun x => x.Prime).card : ℤ) +
      ((S.filter fun x => (x + 2).Prime).card : ℤ) - (S.card : ℤ) ∧
    3 * (S.card : ℤ) - (∑ x ∈ S, (splitFullCount P₅ x : ℤ)) -
        (∑ x ∈ S, (splitFullCount P₃ (x + 2) : ℤ)) ≤
      ((S.filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by
  intro S
  have hlin_pt : ∀ x ∈ S,
      (3 : ℤ) - (splitFullCount P₅ x : ℤ) - (splitFullCount P₃ (x + 2) : ℤ) =
        (if x.Prime then (1 : ℤ) else 0) + (if (x + 2).Prime then (1 : ℤ) else 0) - 1 := by
    intro x hx
    obtain ⟨hx_bi, _, _⟩ := mem_filter.mp hx
    obtain ⟨_, _, hq5, hq3, hle5, hle3, hp2_5, hp2_3⟩ :=
      twin_openPrimeSq_cubeRoot_zero_qpow_and_zero_triprimes hb hconsec hpow3 hx
    obtain ⟨hx2, _, _, _⟩ := twin_carrier_bounds hb hx_bi
    have ⟨hacc5, hacc3⟩ : (∀ q ∈ x.primeFactors, P₅ q) ∧ (∀ q ∈ (x + 2).primeFactors, P₃ q) := by
      unfold twinBilateralCarrier at hx_bi
      obtain ⟨hx4, h3⟩ := mem_filter.mp hx_bi
      obtain ⟨_, h5⟩ := mem_filter.mp hx4
      exact ⟨h5, h3⟩
    have hsf5 : splitFullCount P₅ x = 2 ^ (x.primeFactors.card - 1) := by
      unfold splitFullCount
      have hc : 1 < x ∧ ∀ q ∈ x.primeFactors, P₅ q := ⟨by linarith, hacc5⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hsf3 : splitFullCount P₃ (x + 2) = 2 ^ ((x + 2).primeFactors.card - 1) := by
      unfold splitFullCount
      have hc : 1 < x + 2 ∧ ∀ q ∈ (x + 2).primeFactors, P₃ q := ⟨by linarith, hacc3⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hsf_eq : ∀ {P_acc : ℕ → Prop} [DecidablePred P_acc] {y : ℕ},
        splitFullCount P_acc y = 2 ^ (y.primeFactors.card - 1) →
        (¬ y.Prime → y.primeFactors.card = 2) →
        (splitFullCount P_acc y : ℤ) = if y.Prime then 1 else 2 := by
      intro P_acc _ y hsf hp2
      by_cases hp : y.Prime
      · rw [hsf, hp.primeFactors, Finset.card_singleton]; simp [hp]
      · rw [hsf, hp2 hp]; simp [hp]
    have h1 := hsf_eq hsf5 (fun hnp => (hp2_5 hnp).2)
    have h2 := hsf_eq hsf3 (fun hnp => (hp2_3 hnp).2)
    rw [h1, h2]
    by_cases h5 : x.Prime <;> by_cases h3 : (x + 2).Prime <;> simp [h5, h3]
  have hsum_eq :
      3 * (S.card : ℤ) - (∑ x ∈ S, (splitFullCount P₅ x : ℤ)) -
          (∑ x ∈ S, (splitFullCount P₃ (x + 2) : ℤ)) =
        ∑ x ∈ S, ((3 : ℤ) - (splitFullCount P₅ x : ℤ) - (splitFullCount P₃ (x + 2) : ℤ)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (3 : ℤ)]
  have hpi5 : ((S.filter fun x => x.Prime).card : ℤ) = ∑ x ∈ S, if x.Prime then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  have hpi3 : ((S.filter fun x => (x + 2).Prime).card : ℤ) =
      ∑ x ∈ S, if (x + 2).Prime then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  have hpit : ((S.filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) =
      ∑ x ∈ S, if x.Prime ∧ (x + 2).Prime then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  constructor
  · rw [hsum_eq, Finset.sum_congr rfl hlin_pt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpi5, hpi3]
  · rw [hsum_eq, Finset.sum_congr rfl hlin_pt, hpit]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h5 : x.Prime <;> by_cases h3 : (x + 2).Prime <;> simp [h5, h3]

/-- **Open Consecutive-Prime-Square Pure Twin Receiver:**
whenever `C₁,₅ + C₁,₃ < 3 * M` inside `(p₁², p₂²)` at cube-root cutoff `p₂² < (b + 1)^3`,
extracts an explicit localized Twin Prime pair `p₁² < x < x + 2 < p₂²`! -/
theorem exists_twin_prime_in_openPrimeSq_of_pure_headroom
    (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] {p₁ p₂ : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ q : ℕ, q.Prime → p₁ < q → p₂ ≤ q)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hhead : (∑ x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b, (splitFullCount P₅ x : ℤ)) +
        (∑ x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b, (splitFullCount P₃ (x + 2) : ℤ)) <
        3 * ((twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).card : ℤ)) :
    ∃ x, p₁ ^ 2 < x ∧ x + 2 < p₂ ^ 2 ∧ x.Prime ∧ (x + 2).Prime := by
  have hle := (twin_openPrimeSq_cubeRoot_pure_zero_correction_identity P₅ P₃ hb hconsec hpow3).2
  have hpos : (0 : ℤ) <
      (((twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by
    linarith
  have hcard : 0 < ((twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b).filter fun x => x.Prime ∧ (x + 2).Prime).card := by
    exact_mod_cast hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  obtain ⟨hx_car, h5, h3⟩ := mem_filter.mp hx
  obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hx_car
  exact ⟨x, hlo, hhi, h5, h3⟩

-- ============================================================================
-- Section 3: Localized Anchored Sub-Wheel & Exact 2-Ray Bonferroni Dominance
-- ============================================================================

/-- **Localized Anchored Sub-Wheel & Exact 2-Ray Bonferroni Dominance on `(p₁², p₂²)`:**
for ANY localized twin-center window `U : Finset ℕ`, prime bank `qs : Fin k → ℕ`, and anchored
sub-bank `I_sub : Finset (Fin k)`, exact surviving twin centers are bounded simultaneously by BOTH
the anchored sub-wheel count (`I_sub`) AND Exact 2-Ray Bonferroni over all `k` primes! -/
theorem twin_localized_anchored_and_twoRay_dominance {k : ℕ}
    (U : Finset ℕ) (qs : Fin k → ℕ) (I_sub : Finset (Fin k)) :
    ((U \ (Finset.univ.biUnion fun i => twinCenterStrikeSet U (qs i))).card : ℤ) ≤
      ((U \ (I_sub.biUnion fun i => twinCenterStrikeSet U (qs i))).card : ℤ) ∧
    ((U \ (Finset.univ.biUnion fun i => twinCenterStrikeSet U (qs i))).card : ℤ) ≤
      (U.card : ℤ) - (∑ i : Fin k, ((U ∩ twinCenterStrikeSet U (qs i)).card : ℤ)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
          ((U ∩ twinCenterStrikeSet U (qs p.1) ∩ twinCenterStrikeSet U (qs p.2)).card : ℤ) := by
  constructor
  · have hmono : U \ (Finset.univ.biUnion fun i => twinCenterStrikeSet U (qs i)) ⊆
        U \ (I_sub.biUnion fun i => twinCenterStrikeSet U (qs i)) := by
      intro x hx
      obtain ⟨hxU, hxnot⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨hxU, fun hmem => hxnot ?_⟩
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hmem
      exact mem_biUnion.mpr ⟨i, mem_univ i, hxi⟩
    exact_mod_cast Finset.card_le_card hmono
  · exact twin_localized_twoRay_bonferroni_ub U qs

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
