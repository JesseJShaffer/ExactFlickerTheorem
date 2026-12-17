import Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachRaisedCutoffTriprimeAndBilateralMirrorBridge
import Goldbach.Research.LegendreFirstOwner.LegendreClearShellCubeRootAndShortProgIpBridge

set_option autoImplicit false

/-!
# Neon Path 08 (`v3.77.0`) · Burner 1 (Binary Goldbach): Cube-Root Mirror Cofactor Primality, 3-Pair Mod-12 Chiral Zero-Square Extinction, Disjoint `#052` Pure-`P-2` Bilinear Semiprime Partition, & Short-Progression Anchored/2-Ray Mirror Floor

Pure discrete `ℕ` / `ℤ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` non-constructive choice).

Promotes the verified Phase-1 Probe 1 Goldbach discoveries
(`V377_GoldbachTwinCubeRootShortProgLab/receipt_probe1_goldbach_v377.json`: `305/305` chiral exact,
`0` `Q_pow`, `0` triprimes, `105/105` `E ≡ 4 mod 6` full-carrier exact, `40,750/40,750` prime
cofactors, `0` underestimates, `+487..+1,000` certified Goldbach floors on `50k..250k`):

1. **Cube-Root Mirror Cofactor Automatic Primality & Diagonal `Q_pow` Characterization:**
   - `goldbach_cubeRoot_mirror_cofactor_prime`: for `1 ≤ b`, `E < (b + 1)^3`,
     `a ∈ goldbachMirrorCarrier P_acc E b`, `p.Prime`, `p ∣ E - a`, and `1 < (E - a) / p`,
     the cofactor `(E - a) / p` is AUTOMATICALLY prime!
   - `goldbach_cubeRoot_nonSquarefree_eq_prime_sq`: every non-squarefree mirror arm `E - a` is
     purely a 1D prime square `p ^ 2` (`p.Prime ∧ b < p`, zero `p^3`, zero `p^2 * q`).
   - `goldbach_cubeRoot_composite_is_semiprime_or_primeSq`: every composite mirror arm `E - a` is
     either `p ^ 2` (`b < p`) or a squarefree semiprime `p * u` (`p = (E - a).minFac`, `b < p < u`).
2. **3-Pair Mod-12 Chiral Zero-Square Extinction (`chiralNoSq`):**
   - `chiralNoSq E a := (E - a) % 3 = 2 ∨ (E - a) % 4 = 3` kills every prime square `p ^ 2`
     (`p > 3` ⇒ `p^2 % 3 = 1 ∧ p^2 % 4 = 1`), giving `Squarefree (E - a) ∧ (E - a).primeFactors.card ≤ 2`
     (`goldbach_chiralNoSq_squarefree_of_cubeRoot`) and the pure zero-correction conservation laws
     `2 * M_ch - C₁_ch = π_ch` and `M_ch - Comp_ch = π_ch`
     (`goldbach_chiralNoSq_pure_zero_correction_identity`).
   - On `E % 6 = 4` (`3 ≤ b`), EVERY `a ∈ goldbachMirrorCarrier P_acc E b` automatically obeys
     `(E - a) % 3 = 2` (`goldbach_mod6_4_full_carrier_chiralNoSq`), forcing `goldbachQPow = 0` and
     `2 * M - C₁ = π_mirror` on the ENTIRE carrier (`goldbach_mod6_4_cubeRoot_pure_zero_correction_identity`).
3. **Disjoint `#052` Pure-`P-2` Bilinear Semiprime Partition:**
   - Partitions `goldbachChiralCompSet` disjointly across prime owners `p ∈ (b, √E]`
     (`goldbach_chiralNoSq_comp_card_eq_sum_minFac_slices`) with an exact bijection `a ↦ (E - a) / p`
     onto the prime-cofactor slice `goldbachChiralCofactorSlice P_acc E b p ⊆ Icc (p + 1) ((E - b - 1) / p)`
     (`goldbach_chiralNoSq_slice_card_eq_cofactor_card`).
4. **Sound Anchored Sub-Wheel + Pure-`ℕ` 2-Ray Bonferroni Short-Progression Mirror Floor:**
   - Lifts `periodic_filter_card_range_bounds`, `anchored_subwheel_telescope_le`, and
     `bonferroni_twoRay_card_le` directly onto every shifted cofactor slice
     (`goldbach_shortProg_slice_anchored_and_bonf2_ub`), yielding the unconditional certified floor
     `M_ch - ∑_{b < p ≤ √E} ub(p) ≤ π_ch` (`goldbach_chiralNoSq_shortProg_certified_floor`) and direct
     `GoldbachPrimePair E` extraction (`exists_goldbachPrimePair_of_shortProg_certified_floor`).
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactSpecies.RSC_canonicalDefinitions
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity

section

variable {P_acc : ℕ → Prop} [DecidablePred P_acc] {E b a p : ℕ}

-- ============================================================================
-- Section 1: Cube-Root Mirror Cofactor Automatic Primality & Diagonal `Q_pow`
-- ============================================================================

private lemma goldbachMirror_prime_dvd_gt_b (ha : a ∈ goldbachMirrorCarrier P_acc E b)
    {q : ℕ} (hqp : q.Prime) (hqd : q ∣ E - a) : b < q := by
  have hrough := (mem_filter.mp ha).2.2.2.1
  by_contra hle
  exact hrough q (mem_Icc.mpr ⟨hqp.two_le, Nat.not_lt.mp hle⟩) hqp hqd

private lemma chiral_prime_iff_card_one_and_sqf {y : ℕ} :
    y.Prime ↔ y.primeFactors.card = 1 ∧ Squarefree y := by
  constructor
  · intro hp
    exact ⟨by rw [hp.primeFactors, card_singleton], hp.squarefree⟩
  · rintro ⟨hcard, hsqf⟩
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard
    have hqmem : q ∈ y.primeFactors := by rw [hq_eq]; exact mem_singleton_self q
    obtain ⟨hq, _, _⟩ := Nat.mem_primeFactors.mp hqmem
    have hprod_eq : ∏ r ∈ y.primeFactors, r = q := by rw [hq_eq, prod_singleton]
    have hrad : y = ∏ r ∈ y.primeFactors, r := (Nat.prod_primeFactors_of_squarefree hsqf).symm
    rw [hrad, hprod_eq]
    exact hq

/-- **Cube-Root Mirror Cofactor Automatic Primality (`E < (b + 1)^3`):**
whenever `1 ≤ b`, `E < (b + 1)^3`, `a ∈ goldbachMirrorCarrier P_acc E b`, `p.Prime`, `p ∣ E - a`,
and `1 < (E - a) / p`, the cofactor `(E - a) / p` is AUTOMATICALLY prime! -/
theorem goldbach_cubeRoot_mirror_cofactor_prime (hb : 1 ≤ b) (hpow3 : E < (b + 1) ^ 3)
    (ha : a ∈ goldbachMirrorCarrier P_acc E b) (hp : p.Prime) (hpd : p ∣ E - a)
    (hu1 : 1 < (E - a) / p) :
    ((E - a) / p).Prime := by
  obtain ⟨_, _, _, _⟩ := goldbachMirrorCarrier_props hb ha
  set u := (E - a) / p
  have hmul : p * u = E - a := Nat.mul_div_cancel' hpd
  have hpb : b + 1 ≤ p := Nat.succ_le_of_lt (goldbachMirror_prime_dvd_gt_b ha hp hpd)
  by_contra hnp
  set q := u.minFac
  have hqp : q.Prime := Nat.minFac_prime hu1.ne'
  have hqd_u : q ∣ u := Nat.minFac_dvd u
  have hqd_y : q ∣ E - a := hmul ▸ dvd_mul_of_dvd_right hqd_u p
  have hqb : b + 1 ≤ q := Nat.succ_le_of_lt (goldbachMirror_prime_dvd_gt_b ha hqp hqd_y)
  have hq2 : q * q ≤ u := by
    rw [← sq]
    exact Nat.minFac_sq_le_self (by linarith) hnp
  have hy_le : E - a ≤ E := Nat.sub_le E a
  have hcube : (b + 1) ^ 3 ≤ p * u := by
    have h1 : (b + 1) * (b + 1) ≤ q * q := Nat.mul_le_mul hqb hqb
    have h2 : (b + 1) * ((b + 1) * (b + 1)) ≤ p * u := Nat.mul_le_mul hpb (h1.trans hq2)
    have h3 : (b + 1) ^ 3 = (b + 1) * ((b + 1) * (b + 1)) := by ring
    linarith
  linarith

/-- **Pure 1D Diagonal `Q_pow` Characterization at Cube-Root Cutoff (`E < (b + 1)^3`):**
every non-squarefree mirror arm `E - a` in `goldbachMirrorCarrier P_acc E b` is strictly a pure
prime square `p ^ 2` with `p.Prime` and `b < p` (ZERO `p^3`, ZERO `p^2 * q`)! -/
theorem goldbach_cubeRoot_nonSquarefree_eq_prime_sq (hb : 1 ≤ b) (hpow3 : E < (b + 1) ^ 3)
    (ha : a ∈ goldbachMirrorCarrier P_acc E b) (hnsqf : ¬ Squarefree (E - a)) :
    ∃ q : ℕ, q.Prime ∧ b < q ∧ E - a = q ^ 2 := by
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb ha
  have hnp : ¬ (E - a).Prime := fun hp => hnsqf hp.squarefree
  set q := (E - a).minFac
  set u := (E - a) / q
  have hqp : q.Prime := Nat.minFac_prime (by linarith)
  have hqd : q ∣ E - a := Nat.minFac_dvd (E - a)
  have hmul : q * u = E - a := Nat.mul_div_cancel' hqd
  have hqb : b < q := goldbachMirror_prime_dvd_gt_b ha hqp hqd
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; linarith
  have hu_ne1 : u ≠ 1 := by
    intro h1; rw [h1, mul_one] at hmul; exact hnp (hmul ▸ hqp)
  have hu1 : 1 < u := by
    by_contra hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hle) with h0 | h1
    · exact hu0 h0
    · exact hu_ne1 h1
  have hup : u.Prime := goldbach_cubeRoot_mirror_cofactor_prime hb hpow3 ha hqp hqd hu1
  by_cases heq : q = u
  · refine ⟨q, hqp, hqb, ?_⟩
    rw [← hmul, ← heq, sq]
  · exfalso
    have hcop : Nat.Coprime q u := (Nat.coprime_primes hqp hup).mpr heq
    have hsqf_qu : Squarefree (q * u) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, hqp.squarefree, hup.squarefree⟩
    rw [hmul] at hsqf_qu
    exact hnsqf hsqf_qu

/-- **Exact Cube-Root Dichotomy for Composite Mirror Arms:**
every non-prime mirror arm `E - a` in `goldbachMirrorCarrier P_acc E b` (`1 ≤ b`, `E < (b + 1)^3`)
is either a pure prime square `q ^ 2` (`q.Prime ∧ b < q`) OR a squarefree semiprime `p * u` with
`p = (E - a).minFac`, `u = (E - a) / p`, `p.Prime`, `u.Prime`, `b < p < u`, `p * u = E - a`! -/
theorem goldbach_cubeRoot_composite_is_semiprime_or_primeSq (hb : 1 ≤ b) (hpow3 : E < (b + 1) ^ 3)
    (ha : a ∈ goldbachMirrorCarrier P_acc E b) (hnp : ¬ (E - a).Prime) :
    (∃ q : ℕ, q.Prime ∧ b < q ∧ E - a = q ^ 2) ∨
      (let q := (E - a).minFac
       let u := (E - a) / q
       q.Prime ∧ u.Prime ∧ b < q ∧ q < u ∧ q * u = E - a ∧ Squarefree (E - a)) := by
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb ha
  set q := (E - a).minFac
  set u := (E - a) / q
  have hqp : q.Prime := Nat.minFac_prime (by linarith)
  have hqd : q ∣ E - a := Nat.minFac_dvd (E - a)
  have hmul : q * u = E - a := Nat.mul_div_cancel' hqd
  have hqb : b < q := goldbachMirror_prime_dvd_gt_b ha hqp hqd
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; linarith
  have hu_ne1 : u ≠ 1 := by
    intro h1; rw [h1, mul_one] at hmul; exact hnp (hmul ▸ hqp)
  have hu1 : 1 < u := by
    by_contra hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hle) with h0 | h1
    · exact hu0 h0
    · exact hu_ne1 h1
  have hup : u.Prime := goldbach_cubeRoot_mirror_cofactor_prime hb hpow3 ha hqp hqd hu1
  have hq_le_u : q ≤ u :=
    Nat.minFac_le_of_dvd hup.two_le (hmul ▸ dvd_mul_left u q)
  by_cases heq : q = u
  · left
    exact ⟨q, hqp, hqb, by rw [← hmul, ← heq, sq]⟩
  · right
    have hlt : q < u := lt_of_le_of_ne hq_le_u heq
    have hcop : Nat.Coprime q u := (Nat.coprime_primes hqp hup).mpr heq
    have hsqf : Squarefree (E - a) := by
      rw [← hmul]
      exact Nat.squarefree_mul_iff.mpr ⟨hcop, hqp.squarefree, hup.squarefree⟩
    exact ⟨hqp, hup, hqb, hlt, hmul, hsqf⟩

-- ============================================================================
-- Section 2: 3-Pair Mod-12 Chiral Zero-Square Extinction (`chiralNoSq`)
-- ============================================================================

/-- 3-pair mod-12 chiral non-square predicate on the mirror arm `E - a`:
`(E - a) % 3 = 2 ∨ (E - a) % 4 = 3` (excludes every `p ^ 2` for `p > 3`!). -/
def chiralNoSq (E a : ℕ) : Prop :=
  (E - a) % 3 = 2 ∨ (E - a) % 4 = 3

instance instDecidableChiralNoSq (E a : ℕ) : Decidable (chiralNoSq E a) := by
  unfold chiralNoSq
  infer_instance

/-- Chiral zero-square filtered Goldbach mirror carrier (`chiralNoSq E`). -/
def goldbachChiralCarrier (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : Finset ℕ :=
  (goldbachMirrorCarrier P_acc E b).filter (chiralNoSq E)

/-- Chiral carrier total cardinality `M_ch`. -/
def goldbachChiralM (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : ℕ :=
  (goldbachChiralCarrier P_acc E b).card

/-- Chiral carrier total chart-cell count `C₁_ch`. -/
noncomputable def goldbachChiralC1 (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : ℕ :=
  ∑ a ∈ goldbachChiralCarrier P_acc E b, splitFullCount P_acc (E - a)

/-- Chiral carrier composite mirror-arm subset `Comp_ch_set`. -/
def goldbachChiralCompSet (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : Finset ℕ :=
  (goldbachChiralCarrier P_acc E b).filter fun a => ¬ (E - a).Prime

/-- Chiral carrier composite mirror-arm count `Comp_ch`. -/
def goldbachChiralComp (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : ℕ :=
  (goldbachChiralCompSet P_acc E b).card

/-- Chiral carrier prime mirror-arm count `π_ch`. -/
def goldbachChiralPi (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b : ℕ) : ℕ :=
  ((goldbachChiralCarrier P_acc E b).filter fun a => (E - a).Prime).card

private lemma prime_sq_mod3_and_mod4_of_gt_three {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    q ^ 2 % 3 = 1 ∧ q ^ 2 % 4 = 1 := by
  have hnd3 : ¬ 3 ∣ q := fun hd => by
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    linarith
  have hnd2 : ¬ 2 ∣ q := fun hd => by
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
    linarith
  have hmod3 : q ^ 2 % 3 = 1 := by
    have hlt3 : q % 3 < 3 := Nat.mod_lt q (by norm_num)
    have hne0 : q % 3 ≠ 0 := fun h0 => hnd3 (Nat.dvd_iff_mod_eq_zero.mpr h0)
    rw [sq, Nat.mul_mod]
    cases hr : q % 3 with
    | zero => exact False.elim (hne0 hr)
    | succ k1 =>
      cases k1 with
      | zero => norm_num
      | succ k2 =>
        cases k2 with
        | zero => norm_num
        | succ k3 => exfalso; linarith
  have hmod4 : q ^ 2 % 4 = 1 := by
    have hlt4 : q % 4 < 4 := Nat.mod_lt q (by norm_num)
    have hdiv := Nat.div_add_mod q 4
    rw [sq, Nat.mul_mod]
    cases hr : q % 4 with
    | zero =>
      exfalso
      apply hnd2
      refine ⟨2 * (q / 4), ?_⟩
      linarith
    | succ k1 =>
      cases k1 with
      | zero => norm_num
      | succ k2 =>
        cases k2 with
        | zero =>
          exfalso
          apply hnd2
          refine ⟨2 * (q / 4) + 1, ?_⟩
          linarith
        | succ k3 =>
          cases k3 with
          | zero => norm_num
          | succ k4 => exfalso; linarith
  exact ⟨hmod3, hmod4⟩

/-- **Chiral Zero-Square Extinction at Cube-Root Cutoff (`3 ≤ b`, `E < (b + 1)^3`):**
every `a ∈ goldbachChiralCarrier P_acc E b` satisfies BOTH `Squarefree (E - a)` AND
`(E - a).primeFactors.card ≤ 2` (`0` prime squares, `0` triprimes, `100%` pure `P-2`)! -/
theorem goldbach_chiralNoSq_squarefree_of_cubeRoot (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3)
    (ha : a ∈ goldbachChiralCarrier P_acc E b) :
    Squarefree (E - a) ∧ (E - a).primeFactors.card ≤ 2 := by
  obtain ⟨haMir, hchiral⟩ := mem_filter.mp ha
  have hb1 : 1 ≤ b := by linarith
  have hle2 : (E - a).primeFactors.card ≤ 2 := goldbach_cubeRoot_no_triprimes hb1 hpow3 haMir
  have hsqf : Squarefree (E - a) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hqp hqqd
    have hqd : q ∣ E - a := dvd_trans (dvd_mul_right q q) hqqd
    have hqb : b < q := goldbachMirror_prime_dvd_gt_b haMir hqp hqd
    have hmul_u : q * ((E - a) / q) = E - a := Nat.mul_div_cancel' hqd
    have hq_dvd_u : q ∣ (E - a) / q := by
      obtain ⟨m, hm⟩ := hqqd
      refine ⟨m, ?_⟩
      have hmul2 : q * ((E - a) / q) = q * (q * m) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hqp.pos hmul2
    have hu1 : 1 < (E - a) / q := by
      have hy1 : 1 < E - a := (goldbachMirrorCarrier_props hb1 haMir).2.2.1
      have hu_pos : 0 < (E - a) / q := by
        by_contra h0
        have hz : (E - a) / q = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
        rw [hz, mul_zero] at hmul_u
        linarith
      have hq_le_u : q ≤ (E - a) / q := Nat.le_of_dvd hu_pos hq_dvd_u
      linarith [hqp.two_le]
    have hup : ((E - a) / q).Prime :=
      goldbach_cubeRoot_mirror_cofactor_prime hb1 hpow3 haMir hqp hqd hu1
    have hqu_eq : q = (E - a) / q := (Nat.prime_dvd_prime_iff_eq hqp hup).mp hq_dvd_u
    have hy_sq : E - a = q ^ 2 := by rw [← hmul_u, ← hqu_eq, sq]
    obtain ⟨hm3, hm4⟩ := prime_sq_mod3_and_mod4_of_gt_three hqp (by linarith)
    rcases hchiral with h3 | h4
    · rw [hy_sq] at h3; linarith
    · rw [hy_sq] at h4; linarith
  exact ⟨hsqf, hle2⟩

/-- **Pure Zero-Correction Chiral Goldbach Conservation (`3 ≤ b`, `E < (b + 1)^3`):**
on `goldbachChiralCarrier P_acc E b`, ZERO `Q_pow` and ZERO triprimes survive, yielding BOTH
`2 * M_ch - C₁_ch = π_ch` AND `M_ch - Comp_ch = π_ch` identically! -/
theorem goldbach_chiralNoSq_pure_zero_correction_identity
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3) :
    2 * (goldbachChiralM P_acc E b : ℤ) - (goldbachChiralC1 P_acc E b : ℤ) =
      (goldbachChiralPi P_acc E b : ℤ) ∧
    (goldbachChiralM P_acc E b : ℤ) - (goldbachChiralComp P_acc E b : ℤ) =
      (goldbachChiralPi P_acc E b : ℤ) := by
  have hb1 : 1 ≤ b := by linarith
  set S := goldbachChiralCarrier P_acc E b
  have h1 : 2 * (goldbachChiralM P_acc E b : ℤ) - (goldbachChiralC1 P_acc E b : ℤ) =
      (goldbachChiralPi P_acc E b : ℤ) := by
    have hpt : ∑ x ∈ S, (2 - (splitFullCount P_acc (E - x) : ℤ)) =
        ∑ x ∈ S, (if (E - x).Prime then (1 : ℤ) else 0) := by
      refine sum_congr rfl fun x hx => ?_
      have hxMir : x ∈ goldbachMirrorCarrier P_acc E b := (mem_filter.mp hx).1
      obtain ⟨_, _, hy1, hsf⟩ := goldbachMirrorCarrier_props hb1 hxMir
      obtain ⟨hsqf, hle2⟩ := goldbach_chiralNoSq_squarefree_of_cubeRoot hb hpow3 hx
      by_cases hp : (E - x).Prime
      · simp only [hp, ↓reduceIte]
        rw [hsf, hp.primeFactors, card_singleton]; norm_num
      · simp only [hp, ↓reduceIte]
        have hpos_pf : 1 ≤ (E - x).primeFactors.card :=
          card_pos.mpr (Nat.nonempty_primeFactors.mpr hy1)
        have hne1 : (E - x).primeFactors.card ≠ 1 := fun h1eq =>
          hp (chiral_prime_iff_card_one_and_sqf.mpr ⟨h1eq, hsqf⟩)
        have hcard2 : (E - x).primeFactors.card = 2 := by
          cases hc : (E - x).primeFactors.card with
          | zero => linarith
          | succ k1 =>
            cases k1 with
            | zero => exact False.elim (hne1 hc)
            | succ k2 =>
              cases k2 with
              | zero => rfl
              | succ k3 => linarith
        rw [hsf, hcard2]; norm_num
    have hlhs : ∑ x ∈ S, (2 - (splitFullCount P_acc (E - x) : ℤ)) =
        2 * (goldbachChiralM P_acc E b : ℤ) - (goldbachChiralC1 P_acc E b : ℤ) := by
      unfold goldbachChiralM goldbachChiralC1
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 2]
      push_cast
      rfl
    have hrhs : ∑ x ∈ S, (if (E - x).Prime then (1 : ℤ) else 0) =
        (goldbachChiralPi P_acc E b : ℤ) := by
      unfold goldbachChiralPi
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have h2 : (goldbachChiralM P_acc E b : ℤ) - (goldbachChiralComp P_acc E b : ℤ) =
      (goldbachChiralPi P_acc E b : ℤ) := by
    have hadd : goldbachChiralPi P_acc E b + goldbachChiralComp P_acc E b =
        goldbachChiralM P_acc E b := by
      unfold goldbachChiralPi goldbachChiralComp goldbachChiralCompSet goldbachChiralM
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∑ x ∈ S, ((if (E - x).Prime then 1 else 0) + (if ¬ (E - x).Prime then 1 else 0)) =
          ∑ _x ∈ S, (1 : ℕ) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hp : (E - x).Prime <;> simp [hp]
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
    have haddZ : (goldbachChiralPi P_acc E b : ℤ) + (goldbachChiralComp P_acc E b : ℤ) =
        (goldbachChiralM P_acc E b : ℤ) := by exact_mod_cast hadd
    linarith
  exact ⟨h1, h2⟩

/-- **Full-Carrier Chiral Lock for `E ≡ 4 (mod 6)` (`3 ≤ b`):**
whenever `3 ≤ b` and `E % 6 = 4`, EVERY `a ∈ goldbachMirrorCarrier P_acc E b` automatically obeys
`(E - a) % 3 = 2` (hence `chiralNoSq E a`), so `goldbachChiralCarrier = goldbachMirrorCarrier`! -/
theorem goldbach_mod6_4_full_carrier_chiralNoSq
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hb : 3 ≤ b) (hE : E % 6 = 4) :
    (∀ x ∈ goldbachMirrorCarrier P_acc E b, (E - x) % 3 = 2 ∧ chiralNoSq E x) ∧
    goldbachChiralCarrier P_acc E b = goldbachMirrorCarrier P_acc E b := by
  have hall : ∀ x ∈ goldbachMirrorCarrier P_acc E b, (E - x) % 3 = 2 ∧ chiralNoSq E x := by
    intro x hx
    obtain ⟨hIoo, hxp, _, hrough, _⟩ := mem_filter.mp hx
    obtain ⟨hb_lt_x, hx_lt_E⟩ := mem_Ioo.mp hIoo
    have hnd3_x : ¬ 3 ∣ x := fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hxp).mp hd
      linarith
    have hnd3_y : ¬ 3 ∣ E - x :=
      hrough 3 (mem_Icc.mpr ⟨by norm_num, hb⟩) Nat.prime_three
    have hx_ne0 : x % 3 ≠ 0 := fun h0 => hnd3_x (Nat.dvd_iff_mod_eq_zero.mpr h0)
    have hy_ne0 : (E - x) % 3 ≠ 0 := fun h0 => hnd3_y (Nat.dvd_iff_mod_eq_zero.mpr h0)
    have hE3 : E % 3 = 1 := by
      have hdiv := Nat.div_add_mod E 6
      have hEq : E = 3 * (2 * (E / 6) + 1) + 1 := by linarith
      rw [hEq, Nat.mul_add_mod]
    have hsum_mod : (x % 3 + (E - x) % 3) % 3 = 1 := by
      rw [← Nat.add_mod, Nat.add_sub_of_le hx_lt_E.le, hE3]
    have hx_lt3 : x % 3 < 3 := Nat.mod_lt x (by norm_num)
    have hy_lt3 : (E - x) % 3 < 3 := Nat.mod_lt (E - x) (by norm_num)
    have hy2 : (E - x) % 3 = 2 := by
      cases hrx : x % 3 with
      | zero => exact False.elim (hx_ne0 hrx)
      | succ kx1 =>
        cases kx1 with
        | zero =>
          cases hry : (E - x) % 3 with
          | zero => exact False.elim (hy_ne0 hry)
          | succ ky1 =>
            cases ky1 with
            | zero => rw [hrx, hry] at hsum_mod; norm_num at hsum_mod
            | succ ky2 =>
              cases ky2 with
              | zero => rfl
              | succ ky3 => exfalso; linarith
        | succ kx2 =>
          cases kx2 with
          | zero =>
            cases hry : (E - x) % 3 with
            | zero => exact False.elim (hy_ne0 hry)
            | succ ky1 =>
              cases ky1 with
              | zero => rw [hrx, hry] at hsum_mod; norm_num at hsum_mod
              | succ ky2 =>
                cases ky2 with
                | zero => rfl
                | succ ky3 => exfalso; linarith
          | succ kx3 => exfalso; linarith
    exact ⟨hy2, Or.inl hy2⟩
  refine ⟨hall, ?_⟩
  unfold goldbachChiralCarrier
  rw [Finset.filter_true_of_mem]
  intro x hx
  exact (hall x hx).2

/-- **Full-Carrier `E ≡ 4 (mod 6)` Pure Zero-Correction Identity at Cube-Root Cutoff:**
whenever `3 ≤ b`, `E % 6 = 4`, and `E < (b + 1)^3`, BOTH `goldbachQPow P_acc E b = 0` AND
`2 * M - C₁ = π_mirror` hold on the ENTIRE `goldbachMirrorCarrier P_acc E b`! -/
theorem goldbach_mod6_4_cubeRoot_pure_zero_correction_identity
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hE : E % 6 = 4) (hpow3 : E < (b + 1) ^ 3) :
    goldbachQPow P_acc E b = 0 ∧
    2 * (goldbachM P_acc E b : ℤ) - (goldbachC1 P_acc E b : ℤ) =
      (((goldbachMirrorCarrier P_acc E b).filter fun a => (E - a).Prime).card : ℤ) := by
  have hb1 : 1 ≤ b := by linarith
  have hfull := (goldbach_mod6_4_full_carrier_chiralNoSq P_acc hb hE).2
  have hq0 : goldbachQPow P_acc E b = 0 := by
    unfold goldbachQPow
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxCh : x ∈ goldbachChiralCarrier P_acc E b := hfull.symm ▸ hx
    have hsqf : Squarefree (E - x) := (goldbach_chiralNoSq_squarefree_of_cubeRoot hb hpow3 hxCh).1
    have hy1 : 1 < E - x := (goldbachMirrorCarrier_props hb1 hx).2.2.1
    have hamp1 : x2AbsorberAmp (E - x) = 1 :=
      (x2Absorber_reconstruct_and_squarefree_iff (by linarith)).2.2.mpr hsqf
    unfold annulusPowGuard
    rw [hamp1]
    norm_num
  have hex := goldbach_annulusLin_cubeRoot_exact_eq_pi P_acc hb1 hpow3
  rw [hq0, sub_zero] at hex
  exact ⟨hq0, hex⟩

private lemma exists_goldbachPrimePair_of_chiralPi_pos
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 1 ≤ b) (hpos : 0 < goldbachChiralPi P_acc E b) :
    Nonempty (GoldbachPrimePair E) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hxCh, hyp⟩ := mem_filter.mp hx
  have hxMir : x ∈ goldbachMirrorCarrier P_acc E b := (mem_filter.mp hxCh).1
  obtain ⟨hxp, hxE, _, _⟩ := goldbachMirrorCarrier_props hb hxMir
  rcases le_total x (E - x) with hle | hge
  · exact ⟨⟨x, E - x, hxp, hyp, hle, Nat.add_sub_of_le hxE.le⟩⟩
  · exact ⟨⟨E - x, x, hyp, hxp, hge, Nat.sub_add_cancel hxE.le⟩⟩

/-- **Chiral Goldbach Prime-Pair Extractor (Composite Headroom `Comp_ch < M_ch`):**
whenever `3 ≤ b`, `E < (b + 1)^3`, and `goldbachChiralComp P_acc E b < goldbachChiralM P_acc E b`,
a verified `GoldbachPrimePair E` exists! -/
theorem exists_goldbachPrimePair_of_chiralNoSq_headroom
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3)
    (hlt : goldbachChiralComp P_acc E b < goldbachChiralM P_acc E b) :
    Nonempty (GoldbachPrimePair E) := by
  have hid := (goldbach_chiralNoSq_pure_zero_correction_identity P_acc hb hpow3).2
  have hltZ : (goldbachChiralComp P_acc E b : ℤ) < (goldbachChiralM P_acc E b : ℤ) := by
    exact_mod_cast hlt
  have hposZ : (0 : ℤ) < (goldbachChiralPi P_acc E b : ℤ) := by linarith
  have hpos : 0 < goldbachChiralPi P_acc E b := by exact_mod_cast hposZ
  exact exists_goldbachPrimePair_of_chiralPi_pos P_acc (by linarith) hpos

/-- **Chiral Goldbach Prime-Pair Extractor (`C₁_ch < 2 * M_ch`):**
whenever `3 ≤ b`, `E < (b + 1)^3`, and `goldbachChiralC1 P_acc E b < 2 * goldbachChiralM P_acc E b`,
a verified `GoldbachPrimePair E` exists! -/
theorem exists_goldbachPrimePair_of_chiralNoSq_C1_headroom
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3)
    (hlt : goldbachChiralC1 P_acc E b < 2 * goldbachChiralM P_acc E b) :
    Nonempty (GoldbachPrimePair E) := by
  have hid := (goldbach_chiralNoSq_pure_zero_correction_identity P_acc hb hpow3).1
  have hltZ : (goldbachChiralC1 P_acc E b : ℤ) < 2 * (goldbachChiralM P_acc E b : ℤ) := by
    exact_mod_cast hlt
  have hposZ : (0 : ℤ) < (goldbachChiralPi P_acc E b : ℤ) := by linarith
  have hpos : 0 < goldbachChiralPi P_acc E b := by exact_mod_cast hposZ
  exact exists_goldbachPrimePair_of_chiralPi_pos P_acc (by linarith) hpos

-- ============================================================================
-- Section 3: Disjoint `#052` Pure-`P-2` Bilinear Semiprime Partition
-- ============================================================================

/-- Prime-indexed `#052` LPF slice of composite chiral mirror arms (`(E - a).minFac = p`). -/
def goldbachChiralSlice (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b p : ℕ) : Finset ℕ :=
  (goldbachChiralCompSet P_acc E b).filter fun a => (E - a).minFac = p

/-- Explicit prime-cofactor slice for prime owner `p` inside `Icc (p + 1) ((E - b - 1) / p)`:
all prime cofactors `u` with `p * u < E` whose reflected mirror `a = E - p * u` lies in
`goldbachChiralCarrier P_acc E b`. -/
def goldbachChiralCofactorSlice (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b p : ℕ) : Finset ℕ :=
  (Finset.Icc (p + 1) ((E - b - 1) / p)).filter fun u =>
    u.Prime ∧ p * u < E ∧ (E - p * u) ∈ goldbachChiralCarrier P_acc E b

/-- **Disjoint `#052` LPF Partition of Chiral Composite Mirror Arms Over `p ∈ (b, √E]`:**
every composite mirror arm `a ∈ goldbachChiralCompSet P_acc E b` (`1 ≤ b`) has its unique LPF owner
`p = (E - a).minFac` in `(Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime`, partitioning `Comp_ch` with
ZERO double-counting! -/
theorem goldbach_chiralNoSq_comp_card_eq_sum_minFac_slices
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hb : 1 ≤ b) :
    goldbachChiralComp P_acc E b =
      ∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime,
        (goldbachChiralSlice P_acc E b q).card := by
  unfold goldbachChiralComp goldbachChiralSlice
  refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
  obtain ⟨hxCh, hnp⟩ := mem_filter.mp hx
  have hxMir : x ∈ goldbachMirrorCarrier P_acc E b := (mem_filter.mp hxCh).1
  obtain ⟨_, _, hy1, _⟩ := goldbachMirrorCarrier_props hb hxMir
  have hqp : (E - x).minFac.Prime := Nat.minFac_prime (by linarith)
  have hqd : (E - x).minFac ∣ E - x := Nat.minFac_dvd (E - x)
  have hqb : b + 1 ≤ (E - x).minFac := Nat.succ_le_of_lt (goldbachMirror_prime_dvd_gt_b hxMir hqp hqd)
  have hsq_le : (E - x).minFac * (E - x).minFac ≤ E := by
    have h1 : (E - x).minFac ^ 2 ≤ E - x := Nat.minFac_sq_le_self (by linarith) hnp
    have h2 : E - x ≤ E := Nat.sub_le E x
    rw [sq] at h1
    exact le_trans h1 h2
  have hle_sqrt : (E - x).minFac ≤ Nat.sqrt E := Nat.le_sqrt.mpr hsq_le
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqb, hle_sqrt⟩, hqp⟩

/-- **Exact Bilinear Semiprime Bijection `a ↦ (E - a) / p` (`goldbachChiralSlice ↔ goldbachChiralCofactorSlice`):**
at cube-root cutoff (`3 ≤ b`, `E < (b + 1)^3`), every prime slice `goldbachChiralSlice P_acc E b p`
has the EXACT same cardinality as its prime-cofactor slice `goldbachChiralCofactorSlice P_acc E b p`! -/
theorem goldbach_chiralNoSq_slice_card_eq_cofactor_card
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3) (hp : p.Prime) :
    (goldbachChiralSlice P_acc E b p).card = (goldbachChiralCofactorSlice P_acc E b p).card := by
  have hb1 : 1 ≤ b := by linarith
  refine Finset.card_nbij (fun x => (E - x) / p) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxComp, hmin⟩ := mem_filter.mp (mem_coe.mp hx)
    obtain ⟨hxCh, hnp⟩ := mem_filter.mp hxComp
    have hxMir : x ∈ goldbachMirrorCarrier P_acc E b := (mem_filter.mp hxCh).1
    have hsqf : Squarefree (E - x) := (goldbach_chiralNoSq_squarefree_of_cubeRoot hb hpow3 hxCh).1
    have hdich := goldbach_cubeRoot_composite_is_semiprime_or_primeSq hb1 hpow3 hxMir hnp
    rcases hdich with ⟨q, hqp, _, hsq⟩ | ⟨_, hup, _, hlt, hmul, _⟩
    · exfalso
      have hqq : q * q ∣ E - x := by rw [hsq, sq]
      exact (Nat.squarefree_iff_prime_squarefree.mp hsqf) q hqp hqq
    · rw [hmin] at hup hlt hmul
      obtain ⟨hIoo, _, _, _, _⟩ := mem_filter.mp hxMir
      obtain ⟨hb_lt_x, hx_lt_E⟩ := mem_Ioo.mp hIoo
      have hxb : b + 1 ≤ x := Nat.succ_le_of_lt hb_lt_x
      have hpu_le : p * ((E - x) / p) ≤ E - b - 1 := by
        rw [hmul, Nat.sub_sub]
        exact Nat.sub_le_sub_left hxb E
      have hu_le : (E - x) / p ≤ (E - b - 1) / p := by
        rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]
        exact hpu_le
      have hpu_lt_E : p * ((E - x) / p) < E := by
        rw [hmul]
        exact Nat.sub_lt (by linarith) (by linarith)
      have hrefl : E - p * ((E - x) / p) = x := by
        rw [hmul]
        exact Nat.sub_sub_self hx_lt_E.le
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hlt, hu_le⟩,
        hup, hpu_lt_E, hrefl.symm ▸ hxCh⟩)
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hx₁Comp, hmin₁⟩ := mem_filter.mp (mem_coe.mp hx₁)
    obtain ⟨hx₂Comp, hmin₂⟩ := mem_filter.mp (mem_coe.mp hx₂)
    have hx₁Mir : x₁ ∈ goldbachMirrorCarrier P_acc E b := (mem_filter.mp (mem_filter.mp hx₁Comp).1).1
    have hx₂Mir : x₂ ∈ goldbachMirrorCarrier P_acc E b := (mem_filter.mp (mem_filter.mp hx₂Comp).1).1
    have hx₁E : x₁ < E := (goldbachMirrorCarrier_props hb1 hx₁Mir).2.1
    have hx₂E : x₂ < E := (goldbachMirrorCarrier_props hb1 hx₂Mir).2.1
    have hdvd₁ : p ∣ E - x₁ := hmin₁ ▸ Nat.minFac_dvd (E - x₁)
    have hdvd₂ : p ∣ E - x₂ := hmin₂ ▸ Nat.minFac_dvd (E - x₂)
    have hsub_eq : E - x₁ = E - x₂ := by
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, heq]
    have h1 := Nat.sub_sub_self hx₁E.le
    have h2 := Nat.sub_sub_self hx₂E.le
    rw [← h1, hsub_eq, h2]
  · intro u hu
    obtain ⟨hIcc, hup, hpu_lt, haCh⟩ := mem_filter.mp (mem_coe.mp hu)
    have hp_lt_u : p < u := Nat.lt_of_succ_le (mem_Icc.mp hIcc).1
    set x := E - p * u
    have hEx : E - x = p * u := Nat.sub_sub_self hpu_lt.le
    have hnp : ¬ (E - x).Prime := by
      rw [hEx]
      exact Nat.not_prime_mul hp.ne_one hup.ne_one
    have hmin_eq : (E - x).minFac = p := by
      rw [hEx]
      set q := (p * u).minFac
      have hpu_gt1 : 1 < p * u := by nlinarith [hp.two_le, hup.two_le]
      have hqp : q.Prime := Nat.minFac_prime hpu_gt1.ne'
      have hqd : q ∣ p * u := Nat.minFac_dvd (p * u)
      have hq_le_p : q ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p u)
      rcases hqp.dvd_mul.mp hqd with hqp_d | hqu_d
      · exact (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp_d
      · exfalso
        have hqu : q = u := (Nat.prime_dvd_prime_iff_eq hqp hup).mp hqu_d
        linarith
    have hdiv : (E - x) / p = u := by
      rw [hEx]
      exact Nat.mul_div_cancel_left u hp.pos
    refine ⟨x, mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨haCh, hnp⟩, hmin_eq⟩), hdiv⟩

/-- **Exact Sum of Prime-Cofactor Slices Equals `goldbachChiralComp` at Cube-Root Cutoff:** -/
theorem goldbach_chiralNoSq_comp_eq_sum_cofactor_slices
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3) :
    goldbachChiralComp P_acc E b =
      ∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime,
        (goldbachChiralCofactorSlice P_acc E b q).card := by
  rw [goldbach_chiralNoSq_comp_card_eq_sum_minFac_slices P_acc (by linarith)]
  refine Finset.sum_congr rfl fun q hq => ?_
  exact goldbach_chiralNoSq_slice_card_eq_cofactor_card P_acc hb hpow3 (mem_filter.mp hq).2

-- ============================================================================
-- Section 4: Sound Anchored Sub-Wheel + Pure-`ℕ` 2-Ray Bonferroni Short-Progression Mirror Floor
-- ============================================================================

private lemma shifted_Ico_filter_card_eq_range (P : ℕ → Prop) [DecidablePred P] (u0 K : ℕ) :
    ((Finset.Ico u0 (u0 + K)).filter P).card =
      ((Finset.range K).filter fun j => P (u0 + j)).card := by
  refine Finset.card_nbij (fun u => u - u0) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hIco, hPu⟩ := mem_filter.mp (mem_coe.mp hu)
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hIco
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (Nat.sub_lt_left_of_lt_add hlo hhi), ?_⟩)
    rwa [Nat.add_sub_cancel' hlo]
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hu₁)).1).1
    have h2 := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hu₂)).1).1
    have hadd := congrArg (u0 + ·) heq
    rwa [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2] at hadd
  · intro j hj
    obtain ⟨hjR, hPj⟩ := mem_filter.mp (mem_coe.mp hj)
    have hjlt : j < K := mem_range.mp hjR
    refine ⟨u0 + j, mem_coe.mpr (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, by linarith⟩, hPj⟩), Nat.add_sub_cancel_left u0 j⟩

/-- Canonical shifted-interval rewrite of the cofactor domain `Icc (p + 1) ((E - b - 1) / p)`
with ZERO side conditions (`Icc (p + 1) n = Ico (p + 1) ((p + 1) + (n - p))`). -/
theorem goldbach_cofactor_Icc_eq_shifted_Ico (E b p : ℕ) :
    Finset.Icc (p + 1) ((E - b - 1) / p) =
      Finset.Ico (p + 1) ((p + 1) + ((E - b - 1) / p - p)) := by
  set n := (E - b - 1) / p
  ext u
  simp only [mem_Icc, mem_Ico]
  by_cases hle : n ≤ p
  · have hz : n - p = 0 := Nat.sub_eq_zero_of_le hle
    rw [hz, add_zero]
    constructor <;> (rintro ⟨h1, h2⟩; linarith)
  · have hlt : p < n := Nat.lt_of_not_ge hle
    have hadd : p + 1 + (n - p) = n + 1 := by
      have hsub : p + (n - p) = n := Nat.add_sub_cancel' hlt.le
      linarith
    rw [hadd]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_succ_of_le h2⟩, fun ⟨h1, h2⟩ => ⟨h1, Nat.le_of_lt_succ h2⟩⟩

/-- **Sound Short-Progression Anchored Sub-Wheel & Exact Pure-`ℕ` 2-Ray Bonferroni Cofactor Bound:**
for any prime slice `goldbachChiralCofactorSlice P_acc E b p` whose elements lie inside a shifted
progression `Ico u0 (u0 + K)` passing a `W`-periodic wheel `P` (coarsened to `W_sub`-periodic `P_sub`)
and avoiding a finite strike bank `Q` (`B`), letting `A := (Ico u0 (u0 + K)).filter P`, we have BOTH:
  1. exact phase-free periodic range bounds on `A`: `(K / W) * ρ ≤ A.card ≤ (K / W) * ρ + min (K % W) ρ`,
  2. unified `min` upper bound combining the phase-free anchored sub-wheel ceiling AND the exact
     pure-`ℕ` 2-Ray Bonferroni bound on `(A, Q, B)`! -/
theorem goldbach_shortProg_slice_anchored_and_bonf2_ub
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    {u0 K W W_sub : ℕ}
    (P P_sub : ℕ → Prop) [DecidablePred P] [DecidablePred P_sub]
    (Q : Finset ℕ) (B : ℕ → Finset ℕ)
    (hW : 0 < W) (hWsub : 0 < W_sub)
    (hper : ∀ i, P (i + W) ↔ P i) (hper_sub : ∀ i, P_sub (i + W_sub) ↔ P_sub i)
    (himp : ∀ i, P i → P_sub i)
    (hsub : ∀ u ∈ goldbachChiralCofactorSlice P_acc E b p,
      u0 ≤ u ∧ u < u0 + K ∧ P u ∧ ∀ q ∈ Q, u ∉ B q) :
    let A := (Finset.Ico u0 (u0 + K)).filter P
    let ρ := ((Finset.range W).filter P).card
    let ρ_sub := ((Finset.range W_sub).filter P_sub).card
    let anchoredUB := (K / W) * ρ + min (((K % W) / W_sub) * ρ_sub + min ((K % W) % W_sub) ρ_sub) ρ
    let bonf2UB :=
      A.card + (∑ pq ∈ (Q ×ˢ Q).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
        ∑ q ∈ Q, (A ∩ B q).card
    ((K / W) * ρ ≤ A.card ∧ A.card ≤ (K / W) * ρ + min (K % W) ρ) ∧
    (goldbachChiralCofactorSlice P_acc E b p).card ≤ min anchoredUB bonf2UB := by
  intro A ρ ρ_sub anchoredUB bonf2UB
  set P_shift : ℕ → Prop := fun j => P (u0 + j)
  set P_sub_shift : ℕ → Prop := fun j => P_sub (u0 + j)
  have hper_shift : ∀ j, P_shift (j + W) ↔ P_shift j := fun j => by
    dsimp only [P_shift]; rw [← Nat.add_assoc]; exact hper (u0 + j)
  have hper_sub_shift : ∀ j, P_sub_shift (j + W_sub) ↔ P_sub_shift j := fun j => by
    dsimp only [P_sub_shift]; rw [← Nat.add_assoc]; exact hper_sub (u0 + j)
  have himp_shift : ∀ j, P_shift j → P_sub_shift j := fun j h => himp (u0 + j) h
  have hA_eq : A.card = ((Finset.range K).filter P_shift).card :=
    shifted_Ico_filter_card_eq_range P u0 K
  have hrho_eq : ((Finset.range W).filter P_shift).card = ρ := by
    rw [← shifted_Ico_filter_card_eq_range P u0 W, periodic_filter_card_Ico_block_eq P hW hper u0]
  have hrho_sub_eq : ((Finset.range W_sub).filter P_sub_shift).card = ρ_sub := by
    rw [← shifted_Ico_filter_card_eq_range P_sub u0 W_sub,
      periodic_filter_card_Ico_block_eq P_sub hWsub hper_sub u0]
  have hrange_bds : (K / W) * ρ ≤ A.card ∧ A.card ≤ (K / W) * ρ + min (K % W) ρ := by
    have hbds := periodic_filter_card_range_bounds P_shift hW hper_shift K
    rw [← hA_eq, hrho_eq] at hbds
    exact hbds
  have hslice_sub_filt :
      goldbachChiralCofactorSlice P_acc E b p ⊆ A.filter fun u => ∀ q ∈ Q, u ∉ B q := by
    intro u hu
    obtain ⟨hlo, hhi, hPu, hnotB⟩ := hsub u hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, hPu⟩, hnotB⟩
  have hle_anchored : (goldbachChiralCofactorSlice P_acc E b p).card ≤ anchoredUB := by
    have h1 : (goldbachChiralCofactorSlice P_acc E b p).card ≤ A.card :=
      card_le_card (hslice_sub_filt.trans (filter_subset _ A))
    have h2 := anchored_subwheel_telescope_le P_shift P_sub_shift hW hWsub
      hper_shift hper_sub_shift himp_shift K
    rw [← hA_eq, hrho_eq, hrho_sub_eq] at h2
    exact h1.trans h2
  have hle_bonf2 : (goldbachChiralCofactorSlice P_acc E b p).card ≤ bonf2UB := by
    have h1 : (goldbachChiralCofactorSlice P_acc E b p).card ≤
        (A.filter fun u => ∀ q ∈ Q, u ∉ B q).card :=
      card_le_card hslice_sub_filt
    have h2 := bonferroni_twoRay_card_le A Q B
    have h3 : (goldbachChiralCofactorSlice P_acc E b p).card + ∑ q ∈ Q, (A ∩ B q).card ≤
        A.card + ∑ pq ∈ (Q ×ˢ Q).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card :=
      le_trans (Nat.add_le_add_right h1 _) h2
    exact Nat.le_sub_of_add_le h3
  exact ⟨hrange_bds, le_min hle_anchored hle_bonf2⟩

/-- **Unconditional Certified Short-Progression Chiral Goldbach Floor (`3 ≤ b`, `E < (b + 1)^3`):**
given ANY per-slice sound upper bound `ub : ℕ → ℕ` on `(goldbachChiralCofactorSlice P_acc E b p).card`
across `p ∈ (Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime`, proves unconditionally:
  `M_ch - ∑_{b < p ≤ √E} ub(p) ≤ π_ch`! -/
theorem goldbach_chiralNoSq_shortProg_certified_floor
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3) (ub : ℕ → ℕ)
    (hub : ∀ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime,
      (goldbachChiralCofactorSlice P_acc E b q).card ≤ ub q) :
    (goldbachChiralM P_acc E b : ℤ) -
        (∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime, (ub q : ℤ)) ≤
      (goldbachChiralPi P_acc E b : ℤ) := by
  have hcomp_eq := goldbach_chiralNoSq_comp_eq_sum_cofactor_slices P_acc hb hpow3
  have hcomp_le : goldbachChiralComp P_acc E b ≤
      ∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime, ub q := by
    rw [hcomp_eq]
    exact Finset.sum_le_sum hub
  have hcomp_leZ : (goldbachChiralComp P_acc E b : ℤ) ≤
      ∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime, (ub q : ℤ) := by
    exact_mod_cast hcomp_le
  have hid := (goldbach_chiralNoSq_pure_zero_correction_identity P_acc hb hpow3).2
  linarith

/-- **Direct `GoldbachPrimePair E` Receiver from Certified Short-Progression Mirror Floor:**
whenever `3 ≤ b`, `E < (b + 1)^3`, `ub` sounds every prime-cofactor slice `p ∈ (b, √E]`, and
`∑_{b < p ≤ √E} ub(p) < goldbachChiralM P_acc E b`, a verified `GoldbachPrimePair E` exists! -/
theorem exists_goldbachPrimePair_of_shortProg_certified_floor
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3) (ub : ℕ → ℕ)
    (hub : ∀ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime,
      (goldbachChiralCofactorSlice P_acc E b q).card ≤ ub q)
    (hhead : ∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime, ub q <
      goldbachChiralM P_acc E b) :
    Nonempty (GoldbachPrimePair E) := by
  have hcomp_eq := goldbach_chiralNoSq_comp_eq_sum_cofactor_slices P_acc hb hpow3
  have hcomp_le : goldbachChiralComp P_acc E b ≤
      ∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime, ub q := by
    rw [hcomp_eq]
    exact Finset.sum_le_sum hub
  exact exists_goldbachPrimePair_of_chiralNoSq_headroom P_acc hb hpow3 (lt_of_le_of_lt hcomp_le hhead)

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
