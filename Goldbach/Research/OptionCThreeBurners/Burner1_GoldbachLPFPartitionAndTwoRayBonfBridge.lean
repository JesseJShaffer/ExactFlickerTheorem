import Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachSpeciesAnnihilatorTowerBridge
import Goldbach.Research.LegendreFirstOwner.LPFPairInventoryMomentRatioBridge

set_option autoImplicit false

/-!
# Neon Path 04 (`v3.72.0`) · Burner 1 (Goldbach) — `#052` Disjoint-LPF Partition, Exact Fourth-Root Triprime Conservation, Squarorial `900`, & 2-Ray Bonferroni Bridge

Pure discrete `ℕ` / `ℤ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` `Classical.` syntax).

Promotes the verified Phase-1 Goldbach discoveries from
`V372_GoldbachTwinLPFAndAnalyticKappaLab/probe1_goldbach_lpf_partition_and_two_ray.py`
(`492/492` exact LPF & fourth-root identities across `E = 100..120,120`, `0` high-LPF triprimes,
`0` Squarorial `900` leaks, `0` overpayments ON vs `886` OFF without `#024` `Q_pow`, and `6/6`
2-Ray Bonferroni wins over saturated phase-blind product wheels):
  1. **`#052` Disjoint-LPF First-Owner Partition of Goldbach Mirror Excess (`goldbach_C1_sub_M_eq_sum_tdm_lpf`):**
     Using `#052` `chiLPF`, partitions `C₁ - M` across disjoint prime owners `q ∈ (Icc 2 E).filter Nat.Prime`
     with ZERO crosstalk (`goldbach_lpf_zero_crosstalk`) and exact cofactor doubling along `q = (E - a).minFac`
     (`goldbach_cofactor_lpf_doubling`).
  2. **High-LPF Mirror Pure-Semiprime Cutoff (`goldbach_high_lpf_above_cbrt_le_two`):**
     Whenever `E < (E - a).minFac ^ 3` (`q > ∛E`), proves `(E - a).primeFactors.card ≤ 2` —
     ZERO triprimes exist in `H_q^LPF` above `∛E`.
  3. **Exact Fourth-Root Goldbach Conservation (`goldbach_annulusLin_fourthRoot_eq_pi_sub_two_mul_triprimes`):**
     At `E < (b + 1)^4` (in particular `b = ⌊E^(1/4)⌋`), proves identically:
       `2 * M - C₁ - Q_pow = π_mirror - 2 * |{a ∈ S : (E - a).primeFactors.card = 3}|`,
     yielding the sharp `2 * |ω=3| < π_mirror` `GoldbachPrimePair E` receiver
     (`exists_goldbachPrimePair_of_two_mul_triprimes_lt_pi`).
  4. **Squarorial `900 = (P₃#)²` Mirror-Arm Immunity (`goldbach_squarorial_900_mirror_immune`):**
     Every mirror arm `E - a` on `goldbachMirrorCarrier P_acc E b` (`5 ≤ b`) is strictly coprime
     to `900` (`¬ 4 ∣ E - a`, `¬ 9 ∣ E - a`, `¬ 25 ∣ E - a`).
  5. **Exact 2-Ray Bonferroni Lift & Phase-Blind Wheel Saturation (`goldbach_twoRay_bonferroni_mirror_strike_ub`,
     `goldbach_phase_blind_wheel_saturation`):**
     Transfers `twoRay_bonferroni_card_sdiff_biUnion_le` and `guard_leg371_phase_blind_product_saturation`
     directly onto Goldbach mirror strike families `B_q(E) = {a ∈ U : q ∣ a ∨ q ∣ (E - a)}`.
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactSpecies.RSC_canonicalDefinitions
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

section

variable {P_acc : ℕ → Prop} [DecidablePred P_acc] {E b a : ℕ}

-- ============================================================================
-- Section 1: Goldbach Mirror-Arm Moments & `#052` Disjoint-LPF Partition
-- ============================================================================

/-- Total carrier cardinality `M = (goldbachMirrorCarrier P_acc E b).card`. -/
def goldbachM (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : ℕ :=
  (goldbachMirrorCarrier P_acc E b).card

/-- Total chart-cell sum `C₁ = ∑_{a ∈ S} splitFullCount P_acc (E - a)`. -/
noncomputable def goldbachC1 (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : ℕ :=
  ∑ a ∈ goldbachMirrorCarrier P_acc E b, splitFullCount P_acc (E - a)

/-- Total `#024` prime-power absorber count `Q_pow = ∑_{a ∈ S} annulusPowGuard P_acc (E - a)`. -/
noncomputable def goldbachQPow (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : ℤ :=
  ∑ a ∈ goldbachMirrorCarrier P_acc E b, annulusPowGuard P_acc (E - a)

/-- Exact global sum of Level-1 `annulusLinScore` on Goldbach mirrors equals `2M - C₁ - Q_pow`. -/
theorem goldbach_sum_annulusLinScore_eq (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) :
    ∑ a ∈ goldbachMirrorCarrier P_acc E b, annulusLinScore P_acc (E - a) =
      2 * (goldbachM P_acc E b : ℤ) - (goldbachC1 P_acc E b : ℤ) - goldbachQPow P_acc E b := by
  unfold annulusLinScore goldbachM goldbachC1 goldbachQPow
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  push_cast
  ring

/-- **`#052` Disjoint-LPF First-Owner Partition of Goldbach Mirror Excess `C₁ - M`:**
every `a ∈ goldbachMirrorCarrier P_acc E b` (`1 ≤ b`) obeys `2 ≤ E - a ≤ E`, so `#052` `chiLPF`
partitions `C₁ - M` across disjoint prime owners `q ∈ (Icc 2 E).filter Nat.Prime` with ZERO
double-counting! -/
theorem goldbach_C1_sub_M_eq_sum_tdm_lpf (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 1 ≤ b) :
    (goldbachC1 P_acc E b : ℤ) - (goldbachM P_acc E b : ℤ) =
      ∑ q ∈ (Finset.Icc 2 E).filter Nat.Prime,
        ∑ a ∈ goldbachMirrorCarrier P_acc E b,
          chiLPF (E - a) q * ((splitFullCount P_acc (E - a) : ℤ) - 1) := by
  rw [Finset.sum_comm]
  unfold goldbachC1 goldbachM
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb ha
  have h2y : 2 ≤ E - a := hy1
  have hy_le : E - a ≤ E := Nat.sub_le E a
  have hsum1 : ∑ q ∈ (Finset.Icc 2 E).filter Nat.Prime, chiLPF (E - a) q = 1 := by
    have hpr : (E - a).minFac.Prime := Nat.minFac_prime (by linarith)
    have hmem : (E - a).minFac ∈ (Finset.Icc 2 E).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, le_trans (Nat.minFac_le (by linarith)) hy_le⟩, hpr⟩
    rw [Finset.sum_eq_single_of_mem (E - a).minFac hmem]
    · simp [chiLPF, h2y]
    · intro q _ hne
      unfold chiLPF
      exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hne
  rw [← Finset.sum_mul, hsum1, one_mul]

/-- Zero crosstalk between distinct LPF owners on every Goldbach mirror arm `E - a`. -/
theorem goldbach_lpf_zero_crosstalk {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) (E a : ℕ) :
    chiLPF (E - a) p₁ * chiLPF (E - a) p₂ = 0 :=
  annulus_lpf_zero_crosstalk hne (E - a)

/-- **Exact Cofactor Doubling Law Along `q = (E - a).minFac` on Composite Goldbach Mirrors:**
for every composite mirror arm `y = E - a = q * u` (`1 < u`), `r(y) = r(u)` if `q ∣ u` (`#024`
square repeat) and `r(y) = 2 * r(u)` otherwise (`r(y) ≤ 2 * r(u)` always). -/
theorem goldbach_cofactor_lpf_doubling (hb : 1 ≤ b)
    (ha : a ∈ goldbachMirrorCarrier P_acc E b)
    (hcomp : 1 < (E - a) / (E - a).minFac) :
    let q := (E - a).minFac
    let u := (E - a) / q
    splitFullCount P_acc (E - a) =
      (if q ∣ u then splitFullCount P_acc u else 2 * splitFullCount P_acc u) ∧
    splitFullCount P_acc (E - a) ≤ 2 * splitFullCount P_acc u := by
  intro q u
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb ha
  have hacc : ∀ r ∈ (E - a).primeFactors, P_acc r := (mem_filter.mp ha).2.2.2.2
  have hqp : q.Prime := Nat.minFac_prime (by linarith)
  have hmul : q * u = E - a := Nat.mul_div_cancel' (Nat.minFac_dvd (E - a))
  rw [← hmul] at hacc ⊢
  exact splitFullCount_mul_prime_cases P_acc hqp hcomp hacc

-- ============================================================================
-- Section 2: High-LPF Pure-Semiprime Cutoff & Exact Fourth-Root Conservation
-- ============================================================================

/-- **High-LPF Pure-Semiprime Cutoff on Goldbach Mirrors (`q > ∛E`):**
for EVERY `a ∈ goldbachMirrorCarrier P_acc E b` (`1 ≤ b`), if `E < (E - a).minFac ^ 3`,
then `(E - a).primeFactors.card ≤ 2` — ZERO triprimes exist in `H_q^LPF` above `∛E`! -/
theorem goldbach_high_lpf_above_cbrt_le_two (hb : 1 ≤ b)
    (ha : a ∈ goldbachMirrorCarrier P_acc E b)
    (hcube : E < (E - a).minFac ^ 3) :
    (E - a).primeFactors.card ≤ 2 := by
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb ha
  have hy_pos : 0 < E - a := lt_trans Nat.zero_lt_one hy1
  have hy_le : E - a ≤ E := Nat.sub_le E a
  have hprod_le : ∏ r ∈ (E - a).primeFactors, r ≤ E - a :=
    Nat.le_of_dvd hy_pos (Nat.prod_primeFactors_dvd (E - a))
  have hmin_le : ∀ r ∈ (E - a).primeFactors, (E - a).minFac ≤ r := fun r hr => by
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.minFac_le_of_dvd hrp.two_le hrd
  have hpow_le_prod : (E - a).minFac ^ (E - a).primeFactors.card ≤ ∏ r ∈ (E - a).primeFactors, r := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hmin_le
  by_contra hgt
  have h3 : 3 ≤ (E - a).primeFactors.card := Nat.lt_of_not_ge hgt
  have hpos : 0 < (E - a).minFac := Nat.minFac_pos (E - a)
  have h3le : (E - a).minFac ^ 3 ≤ (E - a).minFac ^ (E - a).primeFactors.card :=
    Nat.pow_le_pow_right hpos h3
  linarith

private lemma goldbach_prime_iff_card_one_and_sqf {y : ℕ} :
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

/-- **EXACT Fourth-Root Goldbach Conservation (`2M - C₁ - Q_pow = π_mirror - 2·|ω=3|`):**
for EVERY `1 ≤ b` and `E < (b + 1)^4` (in particular `b = ⌊E^(1/4)⌋`), because every mirror arm
has `ω(E - a) ∈ {1, 2, 3}`, the Level-1 linear score `2M - C₁ - Q_pow` equals
`π_mirror - 2 * |{a ∈ S : (E - a).primeFactors.card = 3}|` IDENTICALLY! -/
theorem goldbach_annulusLin_fourthRoot_eq_pi_sub_two_mul_triprimes
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 1 ≤ b) (hpow4 : E < (b + 1) ^ 4) :
    2 * (goldbachM P_acc E b : ℤ) - (goldbachC1 P_acc E b : ℤ) - goldbachQPow P_acc E b =
      (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).Prime).card : ℤ) -
        2 * (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).primeFactors.card = 3).card : ℤ) := by
  rw [← goldbach_sum_annulusLinScore_eq P_acc E b]
  have hpi : (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).Prime).card : ℤ) =
      ∑ a ∈ goldbachMirrorCarrier P_acc E b, if (E - a).Prime then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  have htri : (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).primeFactors.card = 3).card : ℤ) =
      ∑ a ∈ goldbachMirrorCarrier P_acc E b, if (E - a).primeFactors.card = 3 then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  rw [hpi, htri, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle3 : (E - a).primeFactors.card ≤ 3 := mirrorCarrier_card_primeFactors_le_of_pow_gt hpow4 ha
  obtain ⟨_, _, hy1, hsf⟩ := goldbachMirrorCarrier_props hb ha
  have hy_ge1 : 1 ≤ E - a := by linarith
  have hamp_iff : x2AbsorberAmp (E - a) = 1 ↔ Squarefree (E - a) :=
    (x2Absorber_reconstruct_and_squarefree_iff hy_ge1).2.2
  have hamp_pos : 0 < x2AbsorberAmp (E - a) := by
    by_contra h0
    have ha0 : x2AbsorberAmp (E - a) = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
    have hmul := (x2Absorber_reconstruct_and_squarefree_iff hy_ge1).1
    rw [ha0, mul_zero, mul_zero] at hmul; linarith
  have hcard_pos : 1 ≤ (E - a).primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hy1)
  have hcases : (E - a).primeFactors.card = 1 ∨ (E - a).primeFactors.card = 2 ∨ (E - a).primeFactors.card = 3 := by
    by_cases h1 : (E - a).primeFactors.card = 1
    · exact Or.inl h1
    · by_cases h2 : (E - a).primeFactors.card = 2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by
          have hge2 : 2 ≤ (E - a).primeFactors.card := Nat.succ_le_of_lt (lt_of_le_of_ne hcard_pos (Ne.symm h1))
          have hge3 : 3 ≤ (E - a).primeFactors.card := Nat.succ_le_of_lt (lt_of_le_of_ne hge2 (Ne.symm h2))
          exact le_antisymm hle3 hge3))
  unfold annulusLinScore annulusPowGuard
  rw [hsf]
  rcases hcases with hc1 | hc2 | hc3
  · rw [hc1]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, show (1 : ℕ) ≠ 3 by norm_num, ↓reduceIte, mul_zero, sub_zero, true_and]
    by_cases hp : (E - a).Prime
    · have hamp1 : x2AbsorberAmp (E - a) = 1 := hamp_iff.mpr hp.squarefree
      rw [hamp1]; simp [hp]
    · have hnsqf : ¬ Squarefree (E - a) := fun hsqf =>
        hp (goldbach_prime_iff_card_one_and_sqf.mpr ⟨hc1, hsqf⟩)
      have hamp_gt : 1 < x2AbsorberAmp (E - a) :=
        lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
      simp [hp, hamp_gt]
  · rw [hc2]
    have hnp : ¬ (E - a).Prime := fun hp => by
      have := hp.primeFactors; rw [this, Finset.card_singleton] at hc2; linarith
    simp [hnp]
  · rw [hc3]
    have hnp : ¬ (E - a).Prime := fun hp => by
      have := hp.primeFactors; rw [this, Finset.card_singleton] at hc3; linarith
    simp [hnp]

/-- **Level-1 Global Goldbach Prime Receiver (ALL Cutoffs `b ≥ 1`):**
strict positivity `C₁ + Q_pow < 2M` at ANY cutoff `b ≥ 1` immediately extracts `GoldbachPrimePair E`! -/
theorem exists_goldbachPrimePair_of_annulusLin_pos
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hb : 1 ≤ b)
    (hhead : (goldbachC1 P_acc E b : ℤ) + goldbachQPow P_acc E b < 2 * (goldbachM P_acc E b : ℤ)) :
    Nonempty (GoldbachPrimePair E) := by
  have hsum : 0 < ∑ a ∈ goldbachMirrorCarrier P_acc E b, annulusLinScore P_acc (E - a) := by
    rw [goldbach_sum_annulusLinScore_eq]; linarith
  have hle : ∑ a ∈ goldbachMirrorCarrier P_acc E b, annulusLinScore P_acc (E - a) ≤
      ∑ a ∈ goldbachMirrorCarrier P_acc E b, if (E - a).Prime then (1 : ℤ) else 0 := by
    refine sum_le_sum fun a ha => ?_
    by_cases hp : (E - a).Prime
    · rw [ite_eq_left_iff.mpr fun h => absurd hp h]
      exact ((goldbach_annulusLin_pointwise_sound hb ha).1 hp).le
    · rw [ite_eq_right_iff.mpr fun h => absurd h hp]
      exact (goldbach_annulusLin_pointwise_sound hb ha).2 hp
  rw [Finset.sum_boole] at hle
  have hcardZ : (0 : ℤ) < (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).Prime).card : ℤ) := by
    linarith
  have hcard : 0 < ((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).Prime).card := by
    exact_mod_cast hcardZ
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hcard
  obtain ⟨haS, hyp⟩ := mem_filter.mp ha_mem
  obtain ⟨hap, haE, _, _⟩ := goldbachMirrorCarrier_props hb haS
  rcases le_total a (E - a) with hle' | hge
  · exact ⟨⟨a, E - a, hap, hyp, hle', Nat.add_sub_of_le haE.le⟩⟩
  · exact ⟨⟨E - a, a, hyp, hap, hge, Nat.sub_add_cancel haE.le⟩⟩

/-- **Sharp Fourth-Root Goldbach Triprime-Comparison Receiver:**
at `E < (b + 1)^4`, `2 * |ω=3| < π_mirror` is EQUIVALENT to `C₁ + Q_pow < 2M` and directly yields
a verified `GoldbachPrimePair E`! -/
theorem exists_goldbachPrimePair_of_two_mul_triprimes_lt_pi
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 1 ≤ b) (hpow4 : E < (b + 1) ^ 4)
    (h : 2 * ((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).primeFactors.card = 3).card <
      ((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).Prime).card) :
    ((goldbachC1 P_acc E b : ℤ) + goldbachQPow P_acc E b < 2 * (goldbachM P_acc E b : ℤ)) ∧
    Nonempty (GoldbachPrimePair E) := by
  have hid := goldbach_annulusLin_fourthRoot_eq_pi_sub_two_mul_triprimes P_acc hb hpow4
  have hz : (2 * ((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).primeFactors.card = 3).card : ℤ) <
      (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).Prime).card : ℤ) := by
    exact_mod_cast h
  have hhead : (goldbachC1 P_acc E b : ℤ) + goldbachQPow P_acc E b < 2 * (goldbachM P_acc E b : ℤ) := by
    linarith
  exact ⟨hhead, exists_goldbachPrimePair_of_annulusLin_pos P_acc hb hhead⟩

-- ============================================================================
-- Section 3: Squarorial `900` Mirror Immunity & 2-Ray Bonferroni Goldbach Lift
-- ============================================================================

/-- **Squarorial `900 = (P₃#)²` Mirror-Arm 2nd-Timing Immunity (`5 ≤ b`):**
every mirror arm `E - a` in `goldbachMirrorCarrier P_acc E b` (`5 ≤ b`) is strictly coprime to
`900`, eliminating all `2² = 4`, `3² = 9`, and `5² = 25` square-power leaks identically! -/
theorem goldbach_squarorial_900_mirror_immune (hb : 5 ≤ b)
    (ha : a ∈ goldbachMirrorCarrier P_acc E b) :
    Nat.Coprime (E - a) 900 ∧ ¬ (4 ∣ E - a) ∧ ¬ (9 ∣ E - a) ∧ ¬ (25 ∣ E - a) := by
  have hrough_fin := (mem_filter.mp ha).2.2.2.1
  have h2 : ¬ 2 ∣ (E - a) := hrough_fin 2 (mem_Icc.mpr ⟨by norm_num, by linarith⟩) Nat.prime_two
  have h3 : ¬ 3 ∣ (E - a) := hrough_fin 3 (mem_Icc.mpr ⟨by norm_num, by linarith⟩) Nat.prime_three
  have h5 : ¬ 5 ∣ (E - a) := hrough_fin 5 (mem_Icc.mpr ⟨by norm_num, hb⟩) Nat.prime_five
  have hcop2 : Nat.Coprime (E - a) 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
  have hcop3 : Nat.Coprime (E - a) 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  have hcop5 : Nat.Coprime (E - a) 5 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5).symm
  have h900 : (900 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
  refine ⟨?_, fun h => h2 (dvd_trans (by norm_num : 2 ∣ 4) h),
      fun h => h3 (dvd_trans (by norm_num : 3 ∣ 9) h),
      fun h => h5 (dvd_trans (by norm_num : 5 ∣ 25) h)⟩
  rw [h900]
  exact ((hcop2.pow_right 2).mul_right (hcop3.pow_right 2)).mul_right (hcop5.pow_right 2)

/-- Goldbach bilateral mirror strike set at prime modulus `q` inside candidate universe `U`:
all `a ∈ U` with `q ∣ a ∨ q ∣ (E - a)`. -/
def goldbachMirrorStrikeSet (U : Finset ℕ) (E q : ℕ) : Finset ℕ :=
  U.filter fun a => q ∣ a ∨ q ∣ (E - a)

/-- **Exact 2-Ray Bonferroni Upper Bound on Goldbach Shifted Mirror Survival:**
for ANY finite candidate universe `U : Finset ℕ` and ANY finite prime list `qs : Fin k → ℕ`,
the count of candidates `a ∈ U` avoiding BOTH `qs i ∣ a` and `qs i ∣ (E - a)` obeys the exact
2-Ray Bonferroni upper bound using ONLY individual primes `qs i` and pairs `(qs i, qs j)` —
completely bypassing `v3.71-GUARD-LEG-01` product-period overflow! -/
theorem goldbach_twoRay_bonferroni_mirror_strike_ub {k : ℕ}
    (U : Finset ℕ) (E : ℕ) (qs : Fin k → ℕ) :
    ((U \ (Finset.univ.biUnion fun i => goldbachMirrorStrikeSet U E (qs i))).card : ℤ) ≤
      (U.card : ℤ) - (∑ i : Fin k, ((U ∩ goldbachMirrorStrikeSet U E (qs i)).card : ℤ)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
          ((U ∩ goldbachMirrorStrikeSet U E (qs p.1) ∩ goldbachMirrorStrikeSet U E (qs p.2)).card : ℤ) :=
  twoRay_bonferroni_card_sdiff_biUnion_le U (fun i => goldbachMirrorStrikeSet U E (qs i))

/-- **Goldbach Shifted-Progression Phase-Blind Product-Wheel Saturation (`v3.71-GUARD-LEG-01`):**
whenever the wheel period `W` exceeds the Goldbach candidate progression length `span` (`span < W`)
and `span ≤ surv`, the phase-blind product bound collapses identically to `span`. -/
theorem goldbach_phase_blind_wheel_saturation {span W surv : ℕ}
    (hlt : span < W) (hle : span ≤ surv) :
    (span / W) * surv + min (span % W) surv = span :=
  guard_leg371_phase_blind_product_saturation hlt hle

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
