import TwinPrimes.Research.OptionCThreeBurners.Burner2_TwinBilateralSpeciesTowerBridge
import Goldbach.Research.LegendreFirstOwner.LPFPairInventoryMomentRatioBridge

set_option autoImplicit false

/-!
# Neon Path 04 (`v3.72.0`) · Burner 2 (Twin Primes) — Bilateral `#052` Disjoint-LPF Partition, Cross-Arm Zero Crosstalk, Fourth-Root Conservation, Squarorial `900`, & Localized `[p_n^2, p_{n+1}^2)` 2-Ray Bonferroni Bridge

Pure discrete `ℕ` / `ℤ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` `Classical.` syntax).

Promotes the verified Phase-1 Twin Primes discoveries from
`V372_GoldbachTwinLPFAndAnalyticKappaLab/probe2_twin_bilateral_lpf_and_localized_two_ray.py`
(`59/59` localized first-wave windows `[p_n^2, p_{n+1}^2)` + `4` wide landmarks up to `120,000`:
`59/59` bilateral LPF & fourth-root exact, `0` cross-arm LPF collisions, `0` high-LPF triprimes,
`0` Squarorial `900` leaks, `0` composite overpayments ON vs `(125, 127)` leaking `+1` OFF,
`59/59` phase-blind active primorial wheel saturation vs `59/59` 2-Ray Bonferroni strict tightening):
  1. **Cross-Arm `#052` Zero Crosstalk (`twin_cross_arm_coprime_minFac_ne`, `twin_cross_arm_lpf_zero_crosstalk`):**
     For EVERY `x ∈ twinBilateralCarrier P₅ P₃ U b` (`1 ≤ b`), `x ≡ 5 (mod 12)` forces
     `Nat.Coprime x (x + 2)`, hence `x.minFac ≠ (x + 2).minFac` and `chiLPF x q * chiLPF (x + 2) q = 0`
     for EVERY prime `q`! Every prime owner strikes AT MOST ONE arm of any `(x, x + 2)` twin pair.
  2. **Bilateral `#052` Disjoint-LPF Partition (`twin_bilateral_excess_eq_sum_tdm_lpf`):**
     Partitions `(C₁,₅ - M) + (C₁,₃ - M)` across disjoint prime owners `q ∈ (Icc 2 U).filter Nat.Prime`
     with ZERO double-counting and exact cofactor doubling (`twin_arm_cofactor_lpf_doubling`).
  3. **Bilateral High-LPF Pure-Semiprime Cutoff (`twin_high_lpf_above_cbrt_le_two`):**
     Whenever `U < x.minFac ^ 3` (resp. `U < (x + 2).minFac ^ 3`), proves `x.primeFactors.card ≤ 2`
     (resp. `(x + 2).primeFactors.card ≤ 2`).
  4. **Bilateral Level-1 Join `twinLinJoin` Soundness (`∀ b ≥ 1`) & Exact Fourth-Root Conservation
     (`twin_bilateral_lin_fourthRoot_exact`):**
     Proves `3M - C₁,₅ - C₁,₃ - Q₅ - Q₃ ≤ π_twin` at EVERY `b ≥ 1`, extracts a verified twin prime
     pair when positive (`exists_twin_prime_of_linJoin_pos`), and at `U < (b + 1)^4` proves identically:
       `3M - C₁,₅ - C₁,₃ - Q₅ - Q₃ = π₅ + π₃ - M - 2 * (|ω₅ = 3| + |ω₃ = 3|)`.
  5. **Bilateral Squarorial `900` Immunity (`twin_squarorial_900_bilateral_immune`), Localized
     `[p_n^2, p_{n+1}^2)` 2-Ray Bonferroni Bound (`twin_localized_twoRay_bonferroni_ub`), and
     Formal Localized Product-Period Saturation (`twin_localized_phase_blind_primorial_saturation`).**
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
-- Section 1: Bilateral Level-1 Join, Carrier Props, & Cross-Arm `#052` Zero Crosstalk
-- ============================================================================

/-- Bilateral Level-1 Twin Species join (`c = 1`): `annulusLinScore P₅ x + annulusLinScore P₃ (x + 2) - 1`. -/
noncomputable def twinLinJoin (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] (x : ℕ) : ℤ :=
  annulusLinScore P₅ x + annulusLinScore P₃ (x + 2) - 1

/-- Total bilateral carrier count `M`. -/
def twinM (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] (U b : ℕ) : ℕ :=
  (twinBilateralCarrier P₅ P₃ U b).card

/-- Left-arm (`R5`) chart-cell total `C₁,₅`. -/
noncomputable def twinC1Left (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] (U b : ℕ) : ℕ :=
  ∑ x ∈ twinBilateralCarrier P₅ P₃ U b, splitFullCount P₅ x

/-- Right-arm (`R7`) chart-cell total `C₁,₃`. -/
noncomputable def twinC1Right (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] (U b : ℕ) : ℕ :=
  ∑ x ∈ twinBilateralCarrier P₅ P₃ U b, splitFullCount P₃ (x + 2)

/-- Left-arm (`R5`) `#024` prime-power absorber total `Q₅`. -/
noncomputable def twinQPowLeft (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] (U b : ℕ) : ℤ :=
  ∑ x ∈ twinBilateralCarrier P₅ P₃ U b, annulusPowGuard P₅ x

/-- Right-arm (`R7`) `#024` prime-power absorber total `Q₃`. -/
noncomputable def twinQPowRight (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] (U b : ℕ) : ℤ :=
  ∑ x ∈ twinBilateralCarrier P₅ P₃ U b, annulusPowGuard P₃ (x + 2)

/-- Exact global sum of `twinLinJoin` equals `3M - C₁,₅ - C₁,₃ - Q₅ - Q₃`. -/
theorem twin_sum_linJoin_eq (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] (U b : ℕ) :
    ∑ x ∈ twinBilateralCarrier P₅ P₃ U b, twinLinJoin P₅ P₃ x =
      3 * (twinM P₅ P₃ U b : ℤ) - (twinC1Left P₅ P₃ U b : ℤ) - (twinC1Right P₅ P₃ U b : ℤ) -
        twinQPowLeft P₅ P₃ U b - twinQPowRight P₅ P₃ U b := by
  unfold twinLinJoin annulusLinScore twinM twinC1Left twinC1Right twinQPowLeft twinQPowRight
  have hpt : ∀ x : ℕ,
      ((2 : ℤ) - (splitFullCount P₅ x : ℤ) - annulusPowGuard P₅ x) +
        ((2 : ℤ) - (splitFullCount P₃ (x + 2) : ℤ) - annulusPowGuard P₃ (x + 2)) - 1 =
      (3 : ℤ) - (splitFullCount P₅ x : ℤ) - (splitFullCount P₃ (x + 2) : ℤ) -
        annulusPowGuard P₅ x - annulusPowGuard P₃ (x + 2) := fun _ => by ring
  simp_rw [hpt]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (3 : ℤ)]
  push_cast
  ring

private lemma twinCarrier_mem_props (hb : 1 ≤ b) (hx : x ∈ twinBilateralCarrier P₅ P₃ U b) :
    2 ≤ x ∧ x + 2 ≤ U ∧ x % 12 = 5 ∧
      (∀ q ∈ x.primeFactors, b < q) ∧ (∀ q ∈ (x + 2).primeFactors, b < q) ∧
      (∀ q ∈ x.primeFactors, P₅ q) ∧ (∀ q ∈ (x + 2).primeFactors, P₃ q) := by
  unfold twinBilateralCarrier at hx
  obtain ⟨hx4, hacc3⟩ := mem_filter.mp hx
  obtain ⟨hx3, hacc5⟩ := mem_filter.mp hx4
  obtain ⟨hx2, hr3⟩ := mem_filter.mp hx3
  obtain ⟨hx1, hr5⟩ := mem_filter.mp hx2
  obtain ⟨hIcc, hmod⟩ := mem_filter.mp hx1
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hIcc
  have hx2_ge : 2 ≤ x := by linarith
  have hU_ge2 : 2 ≤ U := by
    by_contra hlt
    have hsub0 : U - 2 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hlt))
    linarith
  have hx2_le : x + 2 ≤ U := Nat.add_le_of_le_sub hU_ge2 hhi
  exact ⟨hx2_ge, hx2_le, hmod, hr5, hr3, hacc5, hacc3⟩

/-- **Cross-Arm Coprimality & Distinct Least Prime Factors (`x ≡ 5 mod 12`):**
for EVERY `x ∈ twinBilateralCarrier P₅ P₃ U b` (`1 ≤ b`), `x` and `x + 2` are coprime, so
`x.minFac ≠ (x + 2).minFac` identically! -/
theorem twin_cross_arm_coprime_minFac_ne (hb : 1 ≤ b)
    (hx : x ∈ twinBilateralCarrier P₅ P₃ U b) :
    Nat.Coprime x (x + 2) ∧ x.minFac ≠ (x + 2).minFac := by
  obtain ⟨hx2, _, hmod, _, _, _, _⟩ := twinCarrier_mem_props hb hx
  have hnot2 : ¬ 2 ∣ x := by
    intro h2
    have hm2 : x % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    have hm12 : x % 2 = (x % 12) % 2 := by
      rw [Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 12)]
    rw [hmod] at hm12
    norm_num at hm12
    linarith
  have hcop2 : Nat.Coprime x 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm
  have hcop : Nat.Coprime x (x + 2) := by
    rw [Nat.coprime_iff_gcd_eq_one, add_comm x 2, Nat.gcd_add_self_right]
    exact hcop2.gcd_eq_one
  refine ⟨hcop, fun heq => ?_⟩
  have hpr : x.minFac.Prime := Nat.minFac_prime (by linarith)
  have hd1 : x.minFac ∣ x := Nat.minFac_dvd x
  have hd2 : x.minFac ∣ x + 2 := by rw [heq]; exact Nat.minFac_dvd (x + 2)
  have hd_gcd : x.minFac ∣ Nat.gcd x (x + 2) := Nat.dvd_gcd hd1 hd2
  rw [hcop.gcd_eq_one] at hd_gcd
  exact hpr.ne_one (Nat.dvd_one.mp hd_gcd)

/-- **Cross-Arm `#052` Zero Crosstalk (`∀ q`, `chiLPF x q * chiLPF (x + 2) q = 0`):**
no prime owner `q` can EVER own BOTH arms `x` and `x + 2` of a bilateral twin candidate! -/
theorem twin_cross_arm_lpf_zero_crosstalk (hb : 1 ≤ b)
    (hx : x ∈ twinBilateralCarrier P₅ P₃ U b) (q : ℕ) :
    chiLPF x q * chiLPF (x + 2) q = 0 := by
  have hne := (twin_cross_arm_coprime_minFac_ne hb hx).2
  unfold chiLPF
  split_ifs with h1 h2
  · exfalso; exact hne (h1.2.trans h2.2.symm)
  · simp
  · simp
  · simp

/-- Same-arm `#052` zero crosstalk on either twin arm (direct lift of `annulus_lpf_zero_crosstalk`). -/
theorem twin_same_arm_lpf_zero_crosstalk {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) (y : ℕ) :
    chiLPF y p₁ * chiLPF y p₂ = 0 :=
  annulus_lpf_zero_crosstalk hne y

-- ============================================================================
-- Section 2: Bilateral `#052` Disjoint-LPF Partition & High-LPF Cutoff
-- ============================================================================

private lemma chiLPF_sum_eq_one_Icc {y U : ℕ} (hy2 : 2 ≤ y) (hyU : y ≤ U) :
    ∑ q ∈ (Finset.Icc 2 U).filter Nat.Prime, chiLPF y q = 1 := by
  have hpr : y.minFac.Prime := Nat.minFac_prime (by linarith)
  have hmem : y.minFac ∈ (Finset.Icc 2 U).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, le_trans (Nat.minFac_le (by linarith)) hyU⟩, hpr⟩
  rw [Finset.sum_eq_single_of_mem y.minFac hmem]
  · simp [chiLPF, hy2]
  · intro q _ hne
    unfold chiLPF
    exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hne

/-- **Bilateral `#052` Disjoint-LPF First-Owner Partition of `(C₁,₅ - M) + (C₁,₃ - M)`:**
partitions the combined excess across BOTH `(R5, R7)` twin arms over disjoint prime owners
`q ∈ (Icc 2 U).filter Nat.Prime` with ZERO double-counting! -/
theorem twin_bilateral_excess_eq_sum_tdm_lpf (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (hb : 1 ≤ b) :
    ((twinC1Left P₅ P₃ U b : ℤ) - (twinM P₅ P₃ U b : ℤ)) +
      ((twinC1Right P₅ P₃ U b : ℤ) - (twinM P₅ P₃ U b : ℤ)) =
      ∑ q ∈ (Finset.Icc 2 U).filter Nat.Prime,
        ∑ x ∈ twinBilateralCarrier P₅ P₃ U b,
          (chiLPF x q * ((splitFullCount P₅ x : ℤ) - 1) +
            chiLPF (x + 2) q * ((splitFullCount P₃ (x + 2) : ℤ) - 1)) := by
  rw [Finset.sum_comm]
  unfold twinC1Left twinC1Right twinM
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx2, hxU, _, _, _, _, _⟩ := twinCarrier_mem_props hb hx
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    chiLPF_sum_eq_one_Icc hx2 (by linarith), chiLPF_sum_eq_one_Icc (by linarith) hxU,
    one_mul, one_mul]

/-- Exact cofactor doubling along `q = y.minFac` on either composite arm (`y = x` or `y = x + 2`). -/
theorem twin_arm_cofactor_lpf_doubling {P_acc : ℕ → Prop} [DecidablePred P_acc] {y : ℕ}
    (hy2 : 2 ≤ y) (hacc : ∀ r ∈ y.primeFactors, P_acc r)
    (hcomp : 1 < y / y.minFac) :
    let q := y.minFac
    let u := y / q
    splitFullCount P_acc y =
      (if q ∣ u then splitFullCount P_acc u else 2 * splitFullCount P_acc u) ∧
    splitFullCount P_acc y ≤ 2 * splitFullCount P_acc u := by
  intro q u
  have hqp : q.Prime := Nat.minFac_prime (by linarith)
  have hmul : q * u = y := Nat.mul_div_cancel' (Nat.minFac_dvd y)
  rw [← hmul] at hacc ⊢
  exact splitFullCount_mul_prime_cases P_acc hqp hcomp hacc

private lemma arm_high_lpf_above_cbrt_le_two {y U : ℕ} (hy2 : 2 ≤ y) (hyU : y ≤ U)
    (hcube : U < y.minFac ^ 3) :
    y.primeFactors.card ≤ 2 := by
  have hy_pos : 0 < y := by linarith
  have hprod_le : ∏ r ∈ y.primeFactors, r ≤ y :=
    Nat.le_of_dvd hy_pos (Nat.prod_primeFactors_dvd y)
  have hmin_le : ∀ r ∈ y.primeFactors, y.minFac ≤ r := fun r hr => by
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.minFac_le_of_dvd hrp.two_le hrd
  have hpow_le_prod : y.minFac ^ y.primeFactors.card ≤ ∏ r ∈ y.primeFactors, r := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hmin_le
  by_contra hgt
  have h3 : 3 ≤ y.primeFactors.card := Nat.lt_of_not_ge hgt
  have h3le : y.minFac ^ 3 ≤ y.minFac ^ y.primeFactors.card :=
    Nat.pow_le_pow_right (Nat.minFac_pos y) h3
  linarith

/-- **Bilateral High-LPF Pure-Semiprime Cutoff (`q > ∛U`):**
for EVERY `x ∈ twinBilateralCarrier P₅ P₃ U b` (`1 ≤ b`), neither arm can be a triprime (`ω ≥ 3`)
when its least prime factor exceeds `∛U`! -/
theorem twin_high_lpf_above_cbrt_le_two (hb : 1 ≤ b)
    (hx : x ∈ twinBilateralCarrier P₅ P₃ U b) :
    (U < x.minFac ^ 3 → x.primeFactors.card ≤ 2) ∧
    (U < (x + 2).minFac ^ 3 → (x + 2).primeFactors.card ≤ 2) := by
  obtain ⟨hx2, hxU, _, _, _, _, _⟩ := twinCarrier_mem_props hb hx
  exact ⟨fun hc => arm_high_lpf_above_cbrt_le_two hx2 (by linarith) hc,
    fun hc => arm_high_lpf_above_cbrt_le_two (by linarith) hxU hc⟩

-- ============================================================================
-- Section 3: Universal Level-1 Soundness & Exact Fourth-Root Bilateral Conservation
-- ============================================================================

private lemma arm_x2AbsorberAmp_pos {y : ℕ} (hy1 : 1 ≤ y) : 0 < x2AbsorberAmp y := by
  by_contra h0
  have ha0 : x2AbsorberAmp y = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hmul := (x2Absorber_reconstruct_and_squarefree_iff hy1).1
  rw [ha0, mul_zero, mul_zero] at hmul; linarith

private lemma arm_prime_iff_card_one_and_sqf {y : ℕ} :
    y.Prime ↔ y.primeFactors.card = 1 ∧ Squarefree y := by
  constructor
  · intro hp
    exact ⟨by rw [hp.primeFactors, card_singleton], hp.squarefree⟩
  · rintro ⟨hcard, hsqf⟩
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
    have hpmem : p ∈ y.primeFactors := by rw [hp_eq]; exact mem_singleton_self p
    obtain ⟨hp, _, _⟩ := Nat.mem_primeFactors.mp hpmem
    have hprod_eq : ∏ q ∈ y.primeFactors, q = p := by rw [hp_eq, prod_singleton]
    have hrad : y = ∏ q ∈ y.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsqf).symm
    rw [hrad, hprod_eq]
    exact hp

private lemma annulusLinScore_arm_sound {P_acc : ℕ → Prop} [DecidablePred P_acc] {y : ℕ}
    (hy1 : 1 < y) (hacc : ∀ q ∈ y.primeFactors, P_acc q) :
    annulusLinScore P_acc y ≤ if y.Prime then (1 : ℤ) else 0 := by
  have hy_ge1 : 1 ≤ y := by linarith
  have hsf : splitFullCount P_acc y = 2 ^ (y.primeFactors.card - 1) := by
    unfold splitFullCount
    exact ite_eq_left_iff.mpr fun h => absurd ⟨hy1, hacc⟩ h
  have hamp_iff : x2AbsorberAmp y = 1 ↔ Squarefree y :=
    (x2Absorber_reconstruct_and_squarefree_iff hy_ge1).2.2
  have hamp_pos : 0 < x2AbsorberAmp y := arm_x2AbsorberAmp_pos hy_ge1
  by_cases hp : y.Prime
  · rw [ite_eq_left_iff.mpr fun h => absurd hp h]
    have hr1 : splitFullCount P_acc y = 1 := by rw [hsf, hp.primeFactors, card_singleton]; norm_num
    have hamp1 : x2AbsorberAmp y = 1 := hamp_iff.mpr hp.squarefree
    unfold annulusLinScore annulusPowGuard; rw [hr1, hamp1]; norm_num
  · rw [ite_eq_right_iff.mpr fun h => absurd h hp]
    have hpos_pf : 1 ≤ y.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hy1)
    rcases eq_or_lt_of_le hpos_pf with h1 | hge2
    · have hr1 : splitFullCount P_acc y = 1 := by rw [hsf, ← h1]; norm_num
      have hnsqf : ¬ Squarefree y := fun hsqf => hp (arm_prime_iff_card_one_and_sqf.mpr ⟨h1.symm, hsqf⟩)
      have hamp_gt : 1 < x2AbsorberAmp y := lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
      unfold annulusLinScore annulusPowGuard; simp [hr1, hamp_gt]
    · have h2le : 2 ≤ splitFullCount P_acc y := by
        rw [hsf]
        have hsub : 1 ≤ y.primeFactors.card - 1 := Nat.le_sub_of_add_le (by linarith)
        exact (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hsub)
      have h2Z : (2 : ℤ) ≤ (splitFullCount P_acc y : ℤ) := by exact_mod_cast h2le
      have hg_nn : 0 ≤ annulusPowGuard P_acc y := by unfold annulusPowGuard; split_ifs <;> norm_num
      unfold annulusLinScore; linarith

/-- **Universal Bilateral Level-1 Pointwise Soundness (`∀ b ≥ 1`, ZERO Overpayments!):**
for EVERY `x ∈ twinBilateralCarrier P₅ P₃ U b`, `twinLinJoin P₅ P₃ x ≤ if x.Prime ∧ (x + 2).Prime then 1 else 0`! -/
theorem twinLinJoin_pointwise_sound (hb : 1 ≤ b)
    (hx : x ∈ twinBilateralCarrier P₅ P₃ U b) :
    twinLinJoin P₅ P₃ x ≤ if x.Prime ∧ (x + 2).Prime then (1 : ℤ) else 0 := by
  obtain ⟨hx2, _, _, _, _, hacc5, hacc3⟩ := twinCarrier_mem_props hb hx
  unfold twinLinJoin
  exact scaled_bilateral_join_le_indicator (by norm_num)
    (annulusLinScore_arm_sound (by linarith) hacc5)
    (annulusLinScore_arm_sound (by linarith) hacc3)

/-- **Global Universal Level-1 Bilateral Twin Floor (`∀ b ≥ 1`):**
`3M - C₁,₅ - C₁,₃ - Q₅ - Q₃ ≤ #{twin primes on carrier}` at EVERY cutoff `b ≥ 1`! -/
theorem twin_bilateral_lin_le_twins (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (hb : 1 ≤ b) :
    3 * (twinM P₅ P₃ U b : ℤ) - (twinC1Left P₅ P₃ U b : ℤ) - (twinC1Right P₅ P₃ U b : ℤ) -
        twinQPowLeft P₅ P₃ U b - twinQPowRight P₅ P₃ U b ≤
      (((twinBilateralCarrier P₅ P₃ U b).filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by
  rw [← twin_sum_linJoin_eq]
  calc ∑ x ∈ twinBilateralCarrier P₅ P₃ U b, twinLinJoin P₅ P₃ x
      ≤ ∑ x ∈ twinBilateralCarrier P₅ P₃ U b, if x.Prime ∧ (x + 2).Prime then (1 : ℤ) else 0 :=
          sum_le_sum fun x hx => twinLinJoin_pointwise_sound hb hx
    _ = (((twinBilateralCarrier P₅ P₃ U b).filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by
          rw [Finset.sum_boole]

/-- **Direct Twin Prime Extraction Receiver (Level 1, Any Cutoff `b ≥ 1`):**
strict positivity of `3M - C₁,₅ - C₁,₃ - Q₅ - Q₃` immediately extracts a verified twin prime pair! -/
theorem exists_twin_prime_of_linJoin_pos (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (hb : 1 ≤ b)
    (hpos : 0 < 3 * (twinM P₅ P₃ U b : ℤ) - (twinC1Left P₅ P₃ U b : ℤ) - (twinC1Right P₅ P₃ U b : ℤ) -
        twinQPowLeft P₅ P₃ U b - twinQPowRight P₅ P₃ U b) :
    ∃ x ∈ twinBilateralCarrier P₅ P₃ U b, x.Prime ∧ (x + 2).Prime := by
  have hle := twin_bilateral_lin_le_twins P₅ P₃ (U := U) hb
  have hcardZ : (0 : ℤ) < (((twinBilateralCarrier P₅ P₃ U b).filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by
    linarith
  have hcard : 0 < ((twinBilateralCarrier P₅ P₃ U b).filter fun x => x.Prime ∧ (x + 2).Prime).card := by
    exact_mod_cast hcardZ
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

private lemma annulusLinScore_arm_fourthRoot_exact {P_acc : ℕ → Prop} [DecidablePred P_acc]
    {y b U : ℕ} (hy1 : 1 < y) (hyU : y ≤ U) (hpow4 : U < (b + 1) ^ 4)
    (hrough : ∀ q ∈ y.primeFactors, b < q) (hacc : ∀ q ∈ y.primeFactors, P_acc q) :
    annulusLinScore P_acc y =
      (if y.Prime then (1 : ℤ) else 0) - 2 * (if y.primeFactors.card = 3 then (1 : ℤ) else 0) := by
  have hy_ge1 : 1 ≤ y := by linarith
  have hprod_le : ∏ q ∈ y.primeFactors, q ≤ y := Nat.le_of_dvd (by linarith) (Nat.prod_primeFactors_dvd y)
  have hlower : (b + 1) ^ y.primeFactors.card ≤ ∏ q ∈ y.primeFactors, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun q hq => Nat.succ_le_of_lt (hrough q hq)
  have hle3 : y.primeFactors.card ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ y.primeFactors.card := Nat.lt_of_not_ge hgt
    have hp4 : (b + 1) ^ 4 ≤ (b + 1) ^ y.primeFactors.card := Nat.pow_le_pow_right (Nat.succ_pos b) h4
    linarith
  have hsf : splitFullCount P_acc y = 2 ^ (y.primeFactors.card - 1) := by
    unfold splitFullCount
    exact ite_eq_left_iff.mpr fun h => absurd ⟨hy1, hacc⟩ h
  have hamp_iff : x2AbsorberAmp y = 1 ↔ Squarefree y :=
    (x2Absorber_reconstruct_and_squarefree_iff hy_ge1).2.2
  have hamp_pos : 0 < x2AbsorberAmp y := arm_x2AbsorberAmp_pos hy_ge1
  have hcard_pos : 1 ≤ y.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hy1)
  have hcases : y.primeFactors.card = 1 ∨ y.primeFactors.card = 2 ∨ y.primeFactors.card = 3 := by
    by_cases h1 : y.primeFactors.card = 1
    · exact Or.inl h1
    · by_cases h2 : y.primeFactors.card = 2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by
          have hge2 : 2 ≤ y.primeFactors.card := Nat.succ_le_of_lt (lt_of_le_of_ne hcard_pos (Ne.symm h1))
          have hge3 : 3 ≤ y.primeFactors.card := Nat.succ_le_of_lt (lt_of_le_of_ne hge2 (Ne.symm h2))
          exact le_antisymm hle3 hge3))
  unfold annulusLinScore annulusPowGuard
  rw [hsf]
  rcases hcases with hc1 | hc2 | hc3
  · rw [hc1]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, show (1 : ℕ) ≠ 3 by norm_num, ↓reduceIte, mul_zero, sub_zero, true_and]
    by_cases hp : y.Prime
    · have hamp1 : x2AbsorberAmp y = 1 := hamp_iff.mpr hp.squarefree
      rw [hamp1]; simp [hp]
    · have hnsqf : ¬ Squarefree y := fun hsqf => hp (arm_prime_iff_card_one_and_sqf.mpr ⟨hc1, hsqf⟩)
      have hamp_gt : 1 < x2AbsorberAmp y := lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
      simp [hp, hamp_gt]
  · rw [hc2]
    have hnp : ¬ y.Prime := fun hp => by
      have := hp.primeFactors; rw [this, Finset.card_singleton] at hc2; linarith
    simp [hnp]
  · rw [hc3]
    have hnp : ¬ y.Prime := fun hp => by
      have := hp.primeFactors; rw [this, Finset.card_singleton] at hc3; linarith
    simp [hnp]

/-- **EXACT Fourth-Root Bilateral Twin Conservation (`U < (b + 1)^4`):**
whenever `1 ≤ b` and `U < (b + 1)^4` (in particular `b = ⌊U^(1/4)⌋`), proves identically:
  `3M - C₁,₅ - C₁,₃ - Q₅ - Q₃ = π₅ + π₃ - M - 2 * (|ω₅ = 3| + |ω₃ = 3|)`! -/
theorem twin_bilateral_lin_fourthRoot_exact (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃]
    (hb : 1 ≤ b) (hpow4 : U < (b + 1) ^ 4) :
    let S := twinBilateralCarrier P₅ P₃ U b
    3 * (twinM P₅ P₃ U b : ℤ) - (twinC1Left P₅ P₃ U b : ℤ) - (twinC1Right P₅ P₃ U b : ℤ) -
        twinQPowLeft P₅ P₃ U b - twinQPowRight P₅ P₃ U b =
      ((S.filter Nat.Prime).card : ℤ) + ((S.filter fun x => (x + 2).Prime).card : ℤ) -
        (S.card : ℤ) -
        2 * (((S.filter fun x => x.primeFactors.card = 3).card : ℤ) +
          ((S.filter fun x => (x + 2).primeFactors.card = 3).card : ℤ)) := by
  intro S
  rw [← twin_sum_linJoin_eq]
  have hpi5 : ((S.filter Nat.Prime).card : ℤ) = ∑ x ∈ S, if x.Prime then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  have hpi3 : ((S.filter fun x => (x + 2).Prime).card : ℤ) = ∑ x ∈ S, if (x + 2).Prime then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  have hcard : (S.card : ℤ) = ∑ _x ∈ S, (1 : ℤ) := by simp
  have ht5 : ((S.filter fun x => x.primeFactors.card = 3).card : ℤ) =
      ∑ x ∈ S, if x.primeFactors.card = 3 then (1 : ℤ) else 0 := by rw [Finset.sum_boole]
  have ht3 : ((S.filter fun x => (x + 2).primeFactors.card = 3).card : ℤ) =
      ∑ x ∈ S, if (x + 2).primeFactors.card = 3 then (1 : ℤ) else 0 := by rw [Finset.sum_boole]
  rw [hpi5, hpi3, hcard, ht5, ht3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx2, hxU, _, hr5, hr3, hacc5, hacc3⟩ := twinCarrier_mem_props hb hx
  have h5 := annulusLinScore_arm_fourthRoot_exact (by linarith) (by linarith) hpow4 hr5 hacc5
  have h3 := annulusLinScore_arm_fourthRoot_exact (by linarith) hxU hpow4 hr3 hacc3
  unfold twinLinJoin
  rw [h5, h3]
  ring

-- ============================================================================
-- Section 4: Bilateral Squarorial `900` Immunity & Localized `[p_n^2, p_{n+1}^2)` 2-Ray Bonferroni
-- ============================================================================

private lemma coprime_900_of_rough5 {y b : ℕ} (hb : 5 ≤ b) (hy : 1 ≤ y)
    (hrough : ∀ q ∈ y.primeFactors, b < q) :
    Nat.Coprime y 900 ∧ ¬ (4 ∣ y) ∧ ¬ (9 ∣ y) ∧ ¬ (25 ∣ y) := by
  have hy0 : y ≠ 0 := by linarith
  have hndvd : ∀ p : ℕ, p.Prime → p ≤ 5 → ¬ p ∣ y := fun p hp hle hdvd => by
    have hgt := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hy0⟩)
    linarith
  have h2 : ¬ 2 ∣ y := hndvd 2 Nat.prime_two (by norm_num)
  have h3 : ¬ 3 ∣ y := hndvd 3 Nat.prime_three (by norm_num)
  have h5 : ¬ 5 ∣ y := hndvd 5 Nat.prime_five (by norm_num)
  have hcop2 : Nat.Coprime y 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
  have hcop3 : Nat.Coprime y 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  have hcop5 : Nat.Coprime y 5 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5).symm
  have h900 : (900 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
  refine ⟨?_, fun h => h2 (dvd_trans (by norm_num : 2 ∣ 4) h),
      fun h => h3 (dvd_trans (by norm_num : 3 ∣ 9) h),
      fun h => h5 (dvd_trans (by norm_num : 5 ∣ 25) h)⟩
  rw [h900]
  exact ((hcop2.pow_right 2).mul_right (hcop3.pow_right 2)).mul_right (hcop5.pow_right 2)

/-- **Bilateral Squarorial `900 = (P₃#)²` Immunity (`5 ≤ b`):**
for EVERY `x ∈ twinBilateralCarrier P₅ P₃ U b` with `5 ≤ b`, BOTH arms `x` and `x + 2` are
strictly coprime to `900` (zero `4`, `9`, or `25` square-power leaks on either arm!). -/
theorem twin_squarorial_900_bilateral_immune (hb : 5 ≤ b)
    (hx : x ∈ twinBilateralCarrier P₅ P₃ U b) :
    (Nat.Coprime x 900 ∧ ¬ (4 ∣ x) ∧ ¬ (9 ∣ x) ∧ ¬ (25 ∣ x)) ∧
    (Nat.Coprime (x + 2) 900 ∧ ¬ (4 ∣ x + 2) ∧ ¬ (9 ∣ x + 2) ∧ ¬ (25 ∣ x + 2)) := by
  obtain ⟨hx2, _, _, hr5, hr3, _, _⟩ := twinCarrier_mem_props (by linarith) hx
  exact ⟨coprime_900_of_rough5 hb (by linarith) hr5,
    coprime_900_of_rough5 hb (by linarith) hr3⟩

/-- Localized twin-center strike set at prime modulus `q` inside any finite window `U`:
all centers `k ∈ U` where `q ∣ (6*k - 1) ∨ q ∣ (6*k + 1)`. -/
def twinCenterStrikeSet (U : Finset ℕ) (q : ℕ) : Finset ℕ :=
  U.filter fun k => q ∣ (6 * k - 1) ∨ q ∣ (6 * k + 1)

/-- **Localized `[p_n^2, p_{n+1}^2)` Exact 2-Ray Bonferroni Twin Survival Upper Bound:**
for ANY localized twin-center window `U : Finset ℕ` and ANY finite prime list `qs : Fin k → ℕ`,
bounds surviving twin centers avoiding `qs i ∣ (6k ± 1)` using ONLY single primes `qs i` and
pairs `(qs i, qs j)` — completely bypassing the `span << P_n#` primorial overflow wall
(`TP-GUARD-V357A-04` + `v3.71-GUARD-LEG-01`)! -/
theorem twin_localized_twoRay_bonferroni_ub {k : ℕ}
    (U : Finset ℕ) (qs : Fin k → ℕ) :
    ((U \ (Finset.univ.biUnion fun i => twinCenterStrikeSet U (qs i))).card : ℤ) ≤
      (U.card : ℤ) - (∑ i : Fin k, ((U ∩ twinCenterStrikeSet U (qs i)).card : ℤ)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
          ((U ∩ twinCenterStrikeSet U (qs p.1) ∩ twinCenterStrikeSet U (qs p.2)).card : ℤ) :=
  twoRay_bonferroni_card_sdiff_biUnion_le U (fun i => twinCenterStrikeSet U (qs i))

/-- **Formal Localized Twin-Window Primorial Saturation (`TP-GUARD-V357A-04` + `v3.71-GUARD-LEG-01`):**
whenever the active primorial wheel `W` exceeds the localized window center count `span` (`span < W`)
and `span ≤ surv`, the phase-blind periodic wheel bound collapses identically to `span`! -/
theorem twin_localized_phase_blind_primorial_saturation {span W surv : ℕ}
    (hlt : span < W) (hle : span ≤ surv) :
    (span / W) * surv + min (span % W) surv = span :=
  guard_leg371_phase_blind_product_saturation hlt hle

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
