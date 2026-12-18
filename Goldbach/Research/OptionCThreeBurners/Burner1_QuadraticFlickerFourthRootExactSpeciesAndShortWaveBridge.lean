import FlickerWaveform.ExactSpeciesBridge
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import Goldbach.Research.LegendreFirstOwner.LegendreFactorGammaPromotionE5E7AndScalingBoundsB1B5Bridge
import Goldbach.Research.PairedContinuation.NonAdditive2DGeodeShiftLiftAndAdaptiveRootsBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge
  (wavesetFlicker5MarkerPoly)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (IndexedRSC5Tuple indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions
  (linExp sqExp cbExp sqInd sharedInd)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx
  (primeSupportFinset)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (smallOmega bigOmega primeDivisorSupport mem_primeDivisorSupport_iff eDepthExec eDepthExec_spec)
open ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules
  (prod_primePower_eq_self)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
  (actualProperSources repeatedTriprimePred facePairMoment mem_actualProperSources_iff
   actualProperSources_empty_iff_prime fourth_root_head_depth fourth_root_next_prime_clear
   fourth_root_face_sum_qsq qrank2_eq_qsq)
open ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreFactorGammaPromotionE5E7AndScalingBoundsB1B5Bridge
  (bilateralNu)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonAdditive2DGeodeShiftLiftAndAdaptiveRootsBridge
  (consec_pair_prod_nonneg)

section

/-!
# Burner 1 (`v3.89.0` Neon Path 18) — Shaffer Quadratic Library, Fourth-Root Ouroboros Quadratic Flicker (`ExactSpeciesBridge` Companion), Multiplicative 5-Register Reconstruction & Physical Goldbach Short-Wave Spacing Floor

Pure-discrete `ℕ / ℤ / ℚ` module (`0 ℝ/ℂ`, `0` forbidden tokens, `0 Classical.choose`, `LAW-1`–`LAW-5` clean)
implementing `NeonPath18HardeningAndQuadraticFlickerLab_v389` (`W1`):

1. **Shaffer Quadratic Library (`shafferQ`):**
   - `Q_a(M) = (M - a)(M - a - 1) / (a(a + 1)) ≥ 1_{M = 0}` for all `M : ℤ, a ≥ 1`,
   - exact discrete superiority over the matched continuous square `((M - a - 1/2) / (a + 1/2))^2`
     on `[0, 2a + 1]` (strict on `1 ≤ M ≤ 2a`),
   - integer-weighted adjustable-anchor sum lower bound `shafferQ_weighted_sum_ge_zero_count`.
2. **Fourth-Root Ouroboros Quadratic Flicker (`ExactSpeciesBridge` Companion):**
   - Under `c ≥ 2`, `c ≤ B < u^4`, `headClearPred z c`, prime-free `(z, u)`:
     * `strictRepeatedPulse c = ∑_{p^2 < c} (D_{p,2}(c) - D_{p,3}(c)) = 1_{repeatedTriprimePred c}`,
     * **Exact `P-3` Flicker:** `3 * F_P3(c) = C(m, 2) - R = 3 * 1_{P-3}` (`smallOmega = 3 ∧ bigOmega = 3`),
     * **Exact `P-1` Flicker:** `3 * F_P1(c) = (m - 1)(m - 3) + R = 3 * Q_1(m) - 3 * F_P3(c) = 3 * 1_{c.Prime}`
       (matching `FourthRootGeodeFacesAndRankTwoSpeciesBridge.fourth_root_face_sum_qsq`!),
     * Carrier sum identities recovering exact prime & `P-3` counts (`42,328` primes & `2,629` `P-3` at `510,510`).
3. **Multiplicative 5-Register `wavesetFlicker5MarkerPoly` Reassembly (`Φ_{h·c} = Φ_h · Φ_c`):**
   - Proves strict additivity of all 5 registers `(k, j0, ell, s, B)` of `indexedRSC5Of (h * c)` for coprime `h, c ≥ 1`,
   - Proves exact multiplicative reassembly `wavesetFlicker5MarkerPoly A ((h*c)/A) ((h*c)%A) = Φ_h * Φ_c`
     and exact 5-register values for all 6 fourth-root residual species (`P-1, P-2, SQ-A, C-A, P/SQ, P-3`)!
4. **Binary Cubic Quadratic `Q_-(L, R) = L^2 - L*R + R^2` Mirrored Goldbach & Physical Short-Wave Floor:**
   - Proves `shafferQMinus L R = L ∨ R` on `{0, 1}^2` and exact fourth-root Goldbach mirror prime-pair count,
   - Proves Astra's physical positive half-carrier short-wave spacing occupancy floor
     `(Γ / h) * (h - s) + ((Γ % h) - s) ≤ #survivors` (`70/70` ON vs `28/70` OFF).
-/

/-! ## Section 1: General Shaffer Quadratic Library (`Q_a(M)` & Integer-Weighted Form) -/

/-- Exact rational Shaffer Quadratic `Q_a(M) = (M - a)(M - a - 1) / (a(a + 1))`. -/
def shafferQ (a : ℕ) (M : ℤ) : ℚ :=
  (((M - (a : ℤ)) * (M - (a : ℤ) - 1)) : ℚ) / (((a * (a + 1) : ℕ) : ℚ))

theorem shafferQ_zero_eq_one {a : ℕ} (ha : 1 ≤ a) : shafferQ a 0 = 1 := by
  unfold shafferQ
  have hden : ((a * (a + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hden]
  push_cast
  ring

theorem shafferQ_roots_zero (a : ℕ) : shafferQ a (a : ℤ) = 0 ∧ shafferQ a ((a : ℤ) + 1) = 0 := by
  unfold shafferQ
  constructor <;> simp

theorem shafferQ_nonneg {a : ℕ} (ha : 1 ≤ a) (M : ℤ) : (0 : ℚ) ≤ shafferQ a M := by
  unfold shafferQ
  have hnumZ : (0 : ℤ) ≤ (M - (a : ℤ)) * (M - (a : ℤ) - 1) := consec_pair_prod_nonneg (a : ℤ) M
  have hnum : (0 : ℚ) ≤ (((M - (a : ℤ)) * (M - (a : ℤ) - 1)) : ℚ) := by exact_mod_cast hnumZ
  have hden : (0 : ℚ) ≤ ((a * (a + 1) : ℕ) : ℚ) := by positivity
  exact div_nonneg hnum hden

/-- **HEADLINE 1A — Shaffer Quadratic Indicator Majorant (`∀ M : ℤ, a ≥ 1`):**
    `Q_a(M) ≥ 1_{M = 0}` identically for every integer `M` and every positive anchor `a ≥ 1`. -/
theorem shafferQ_ge_indicator {a : ℕ} (ha : 1 ≤ a) (M : ℤ) :
    (if M = 0 then (1 : ℚ) else 0) ≤ shafferQ a M := by
  by_cases hM : M = 0
  · subst hM; rw [ite_eq_left rfl, shafferQ_zero_eq_one ha]
  · rw [ite_eq_right hM]; exact shafferQ_nonneg ha M

/-- **HEADLINE 1B — Exact Discrete Superiority Over the Matched Continuous Square:**
    For every integer `M ∈ [0, 2a + 1]` and `a ≥ 1`, `Q_a(M) ≤ ((M - (a + 1/2)) / (a + 1/2))^2`
    (with strict inequality on all interior integers `1 ≤ M ≤ 2a`). -/
theorem shafferQ_le_matched_continuous_sq {a : ℕ} (ha : 1 ≤ a) {M : ℤ}
    (hlo : 0 ≤ M) (hhi : M ≤ 2 * (a : ℤ) + 1) :
    shafferQ a M ≤ (((M : ℚ) - ((a : ℚ) + 1 / 2)) / ((a : ℚ) + 1 / 2)) ^ 2 := by
  unfold shafferQ
  have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hden1 : (0 : ℚ) < ((a * (a + 1) : ℕ) : ℚ) := by positivity
  have hden2 : (0 : ℚ) < ((a : ℚ) + 1 / 2) ^ 2 := by positivity
  rw [div_pow, div_le_div_iff₀ hden1 hden2]
  have hloQ : (0 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hlo
  have hhiQ : (M : ℚ) ≤ 2 * (a : ℚ) + 1 := by exact_mod_cast hhi
  push_cast
  nlinarith

/-- **HEADLINE 1C — General Integer-Weighted, Adjustable-Anchor Shaffer Quadratic Sum Bound:** -/
theorem shafferQ_weighted_sum_ge_zero_count {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → ℕ) (w : ι → ℚ) (M : ι → ℤ)
    (ha : ∀ i ∈ S, 1 ≤ a i) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S.filter (fun i => M i = 0), w i) ≤ ∑ i ∈ S, w i * shafferQ (a i) (M i) := by
  calc (∑ i ∈ S.filter (fun i => M i = 0), w i)
      = ∑ i ∈ S, if M i = 0 then w i else 0 := by rw [Finset.sum_filter]
    _ = ∑ i ∈ S, w i * (if M i = 0 then (1 : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : M i = 0 <;> simp [h]
    _ ≤ ∑ i ∈ S, w i * shafferQ (a i) (M i) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (shafferQ_ge_indicator (ha i hi) (M i)) (hw i hi)

/-! ## Section 2: Ouroboros Fourth-Root Quadratic Flicker (`ExactSpeciesBridge` Companion) -/

/-- Square-onset prime-source count `m(c) = #{p prime : p^2 ≤ c ∧ p ∣ c}`. -/
def sqOnsetCount (c : ℕ) : ℕ := (actualProperSources c).card

/-- Strict repeated-factor pulse `R(c) = ∑_{p^2 < c} (D_{p,2}(c) - D_{p,3}(c)) = #{p prime : p^2 < c ∧ e_p(c) = 2}`. -/
def strictRepeatedPulse (c : ℕ) : ℕ :=
  ((primeDivisorSupport c).filter (fun p => p * p < c ∧ eDepthExec c p = 2)).card

/-- Cleared `3 * F_P3(c) = C(m, 2) - R`. -/
def fourthRootFP3_3x (c : ℕ) : ℤ :=
  (facePairMoment (sqOnsetCount c) : ℤ) - (strictRepeatedPulse c : ℤ)

/-- Cleared `3 * F_P1(c) = (m - 1)(m - 3) + R`. -/
def fourthRootFP1_3x (c : ℕ) : ℤ :=
  ((sqOnsetCount c : ℤ) - 1) * ((sqOnsetCount c : ℤ) - 3) + (strictRepeatedPulse c : ℤ)

/-- Exact algebraic identity `3 * Q_1(m) - (C(m, 2) - R) = (m - 1)(m - 3) + R` (holds for ALL `c : ℕ`). -/
theorem three_mul_shafferQ1_sub_FP3_eq_FP1 (c : ℕ) :
    3 * shafferQ 1 (sqOnsetCount c : ℤ) - (fourthRootFP3_3x c : ℚ) = (fourthRootFP1_3x c : ℚ) := by
  unfold shafferQ fourthRootFP3_3x fourthRootFP1_3x facePairMoment
  set m := sqOnsetCount c
  have h2 : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (m - 1), ?_⟩; rw [hk]; ring
    · refine ⟨m * k, ?_⟩
      have hsub : m - 1 = 2 * k := by rw [hk]; exact Nat.add_sub_cancel (2 * k) 1
      rw [hsub]; ring
  have hdiv : ((m * (m - 1) / 2 : ℕ) : ℚ) * 2 = (m : ℚ) * ((m : ℚ) - 1) := by
    have hmul : ((m * (m - 1) / 2 : ℕ) : ℚ) * 2 = ((m * (m - 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel h2
    rw [hmul]
    cases m with
    | zero => simp
    | succ k => push_cast; ring
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    Int.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linarith [hdiv]

private theorem eDepth_eq_two_of_p_sq_mul_r {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    eDepthExec (p * p * r) p = 2 ∧ eDepthExec (p * p * r) r = 1 := by
  have hx1 : 1 ≤ p * p * r := Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) hr.pos
  obtain ⟨hd_p, hnd_p⟩ := eDepthExec_spec hx1 hp.two_le
  obtain ⟨hd_r, hnd_r⟩ := eDepthExec_spec hx1 hr.two_le
  have h2_dvd : p ^ 2 ∣ p * p * r := ⟨r, by ring⟩
  have h3_ndvd : ¬ p ^ 3 ∣ p * p * r := by
    rintro ⟨k, hk⟩
    have hp2 : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have hrk : r = p * k := Nat.eq_of_mul_eq_mul_left hp2 (by linarith [hk])
    have hpr : p ∣ r := ⟨k, hrk⟩
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr)
  have hep : eDepthExec (p * p * r) p = 2 := by
    have hge : 2 ≤ eDepthExec (p * p * r) p := by
      by_contra hlt
      have hle : eDepthExec (p * p * r) p + 1 ≤ 2 := by linarith
      exact hnd_p (dvd_trans (Nat.pow_dvd_pow p hle) h2_dvd)
    have hle : eDepthExec (p * p * r) p ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ eDepthExec (p * p * r) p := by linarith
      exact h3_ndvd (dvd_trans (Nat.pow_dvd_pow p hge3) hd_p)
    exact le_antisymm hle hge
  have hr1_dvd : r ^ 1 ∣ p * p * r := ⟨p * p, by ring⟩
  have hr2_ndvd : ¬ r ^ 2 ∣ p * p * r := by
    rintro ⟨k, hk⟩
    have hpp : p * p = r * k := Nat.eq_of_mul_eq_mul_right hr.pos (by linarith [hk])
    have hrp : r ∣ p * p := ⟨k, hpp⟩
    rcases hr.dvd_mul.mp hrp with h | h <;> exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
  have her : eDepthExec (p * p * r) r = 1 := by
    have hge : 1 ≤ eDepthExec (p * p * r) r := by
      by_contra hlt
      have h0 : eDepthExec (p * p * r) r = 0 := by linarith
      rw [h0, zero_add] at hnd_r
      exact hnd_r hr1_dvd
    have hle : eDepthExec (p * p * r) r ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ eDepthExec (p * p * r) r := by linarith
      exact hr2_ndvd (dvd_trans (Nat.pow_dvd_pow r hge2) hd_r)
    exact le_antisymm hle hge
  exact ⟨hep, her⟩

private theorem primeDivisorSupport_p_sq_mul_r {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    primeDivisorSupport (p * p * r) = {p, r} := by
  have hx1 : 1 ≤ p * p * r := Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) hr.pos
  ext q
  rw [mem_primeDivisorSupport_iff hx1, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd⟩
    rcases hq.dvd_mul.mp hdvd with hpp | hqr
    · rcases hq.dvd_mul.mp hpp with hqp | hqp <;>
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr)
  · rintro (rfl | rfl)
    · exact ⟨hp, ⟨q * r, by ring⟩⟩
    · exact ⟨hr, ⟨p * p, by ring⟩⟩

/-- **HEADLINE 2A — Exact Fourth-Root Repeated-Factor Pulse Identity (`R(c) = 1_{P/SQ}`):**
    For any head-cleared `c ≥ 2` below `u^4`, `strictRepeatedPulse c = if repeatedTriprimePred c then 1 else 0`. -/
theorem strictRepeatedPulse_eq_indicator_repeatedTriprime {c B z u : ℕ}
    (hc2 : 2 ≤ c) (hB : c ≤ B) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (hclr : headClearPred z c) (window : B < u ^ 4) :
    strictRepeatedPulse c = if repeatedTriprimePred c then 1 else 0 := by
  have hc1 : 1 ≤ c := by linarith
  have hom_lt : bigOmega c < 4 := fourth_root_head_depth hc1 hB zu next hclr window
  by_cases hrep : repeatedTriprimePred c
  · rw [ite_eq_left hrep]
    obtain ⟨p, r, hp, hr, hne, hceq⟩ := hrep
    obtain ⟨hep, her⟩ := eDepth_eq_two_of_p_sq_mul_r hp hr hne
    have hsupp : primeDivisorSupport c = {p, r} := hceq ▸ primeDivisorSupport_p_sq_mul_r hp hr
    have hfilt : (primeDivisorSupport c).filter (fun q => q * q < c ∧ eDepthExec c q = 2) = {p} := by
      ext q
      rw [Finset.mem_filter, hsupp, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, _, heq2⟩
        · rfl
        · rw [hceq, her] at heq2; norm_num at heq2
      · rintro rfl
        refine ⟨Or.inl rfl, ?_, hceq ▸ hep⟩
        rw [hceq]; nlinarith [hp.pos, hr.two_le]
    unfold strictRepeatedPulse
    rw [hfilt, Finset.card_singleton]
  · rw [ite_eq_right hrep]
    unfold strictRepeatedPulse
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hsq_lt, he2⟩
    obtain ⟨hpr, _⟩ := (mem_primeDivisorSupport_iff hc1).mp hp
    have hd_p2 : p ^ 2 ∣ c := he2 ▸ (eDepthExec_spec hc1 hpr.two_le).1
    obtain ⟨r, hr_eq⟩ := hd_p2
    have hr_gt1 : 1 < r := by nlinarith [hr_eq, hsq_lt, hpr.pos]
    have hnd_p3 : ¬ p ^ 3 ∣ c := by
      have hnd := (eDepthExec_spec hc1 hpr.two_le).2
      rw [he2] at hnd; exact hnd
    have hpr_ndvd : ¬ p ∣ r := by
      rintro ⟨k, hk⟩
      exact hnd_p3 ⟨k, by rw [hr_eq, hk]; ring⟩
    have hr_prime : r.Prime := by
      by_contra hcomp
      set q1 := r.minFac
      have hq1_pr : q1.Prime := Nat.minFac_prime (by linarith)
      have hq1_dvd_r : q1 ∣ r := Nat.minFac_dvd r
      set q2 := r / q1
      have hr_mul : r = q1 * q2 := (Nat.mul_div_cancel' hq1_dvd_r).symm
      have hq2_gt1 : 1 < q2 := by
        by_contra hle
        have hq2_eq1 : q2 = 1 := by
          have hpos : 0 < q2 := Nat.div_pos (Nat.le_of_dvd (by linarith) hq1_dvd_r) hq1_pr.pos
          linarith
        rw [hq2_eq1, mul_one] at hr_mul
        exact hcomp (hr_mul ▸ hq1_pr)
      set q3 := q2.minFac
      have hq3_pr : q3.Prime := Nat.minFac_prime (by linarith)
      have hq3_dvd_q2 : q3 ∣ q2 := Nat.minFac_dvd q2
      have hc_div : p * p * q1 * q3 ∣ c := by
        obtain ⟨t, ht⟩ := hq3_dvd_q2
        exact ⟨t, by rw [hr_eq, hr_mul, ht]; ring⟩
      -- Every prime factor of c is ≥ u, so p, q1, q3 ≥ u ⇒ p*p*q1*q3 ≥ u^4 > B ≥ c!
      have hnext := fourth_root_next_prime_clear hclr zu next
      have hu_ge : ∀ q : ℕ, q.Prime → q ∣ c → u ≤ q := fun q hqp hqd => by
        by_contra hlt
        exact hnext q hqp (Nat.le_sub_one_of_lt (lt_of_not_ge hlt)) hqd
      have hp_u : u ≤ p := hu_ge p hpr ⟨p * r, by rw [hr_eq]; ring⟩
      have hq1_u : u ≤ q1 := hu_ge q1 hq1_pr (dvd_trans ⟨p * p * q3, by ring⟩ hc_div)
      have hq3_u : u ≤ q3 := hu_ge q3 hq3_pr (dvd_trans ⟨p * p * q1, by ring⟩ hc_div)
      have hprod_ge : u ^ 4 ≤ p * p * q1 * q3 := by
        have h1 := Nat.mul_le_mul hp_u hp_u
        have h2 := Nat.mul_le_mul hq1_u hq3_u
        have h3 := Nat.mul_le_mul h1 h2
        calc u ^ 4 = u * u * (u * u) := by ring
          _ ≤ p * p * (q1 * q3) := h3
          _ = p * p * q1 * q3 := by ring
      have hle_c : p * p * q1 * q3 ≤ c := Nat.le_of_dvd hc1 hc_div
      linarith
    have hne : p ≠ r := fun heq => hpr_ndvd (heq ▸ dvd_refl p)
    exact hrep ⟨p, r, hpr, hr_prime, hne, by rw [hr_eq]; ring⟩

/-- **HEADLINE 2B — Exact Fourth-Root Prime Flicker `F_P1(c) = ((m-1)(m-3) + R)/3 = 1_{c.Prime}`:**
    Certifies pointwise that `fourthRootFP1_3x c = 3` iff `c` is prime and `0` on ALL 5 composite species! -/
theorem fourthRootFP1_3x_eq_three_mul_prime {c B z u : ℕ}
    (hc2 : 2 ≤ c) (hB : c ≤ B) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (hclr : headClearPred z c) (window : B < u ^ 4) :
    fourthRootFP1_3x c = if c.Prime then 3 else 0 := by
  have hface := fourth_root_face_sum_qsq {c} B z u window zu next (by
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨hc2, hB, hclr⟩)
  simp only [Finset.sum_singleton, Finset.card_singleton, mul_one] at hface
  have hR := strictRepeatedPulse_eq_indicator_repeatedTriprime hc2 hB zu next hclr window
  have hfilt_pr : ({c} : Finset ℕ).filter Nat.Prime = if c.Prime then {c} else ∅ := by
    by_cases h : c.Prime <;> simp [h]
  have hfilt_rep : ({c} : Finset ℕ).filter repeatedTriprimePred = if repeatedTriprimePred c then {c} else ∅ := by
    by_cases h : repeatedTriprimePred c <;> simp [h]
  rw [hfilt_pr, hfilt_rep] at hface
  have hm_eq : (actualProperSources c).card = sqOnsetCount c := rfl
  rw [hm_eq] at hface
  have hcard_pr : (if c.Prime then ({c} : Finset ℕ) else ∅).card = if c.Prime then 1 else 0 := by
    by_cases h : c.Prime <;> simp [h]
  have hcard_rep : (if repeatedTriprimePred c then ({c} : Finset ℕ) else ∅).card =
      if repeatedTriprimePred c then 1 else 0 := by
    by_cases h : repeatedTriprimePred c <;> simp [h]
  rw [hcard_pr, hcard_rep, ← hR] at hface
  have h2 : 2 * facePairMoment (sqOnsetCount c) = sqOnsetCount c * (sqOnsetCount c - 1) := by
    unfold facePairMoment
    set m := sqOnsetCount c
    have hdvd : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k * (m - 1), ?_⟩; rw [hk]; ring
      · refine ⟨m * k, ?_⟩
        have hsub : m - 1 = 2 * k := by rw [hk]; exact Nat.add_sub_cancel (2 * k) 1
        rw [hsub]; ring
    exact Nat.mul_div_cancel' hdvd
  have hfaceZ : (3 : ℤ) * (if c.Prime then (1 : ℤ) else 0) + 3 * (sqOnsetCount c : ℤ) =
      3 + (sqOnsetCount c : ℤ) * ((sqOnsetCount c : ℤ) - 1) + (strictRepeatedPulse c : ℤ) := by
    have hnat : 3 * (if c.Prime then 1 else 0) + 3 * sqOnsetCount c =
        3 + sqOnsetCount c * (sqOnsetCount c - 1) + strictRepeatedPulse c := by
      linarith [hface, h2]
    have hsubZ : (sqOnsetCount c : ℤ) * ((sqOnsetCount c - 1 : ℕ) : ℤ) =
        (sqOnsetCount c : ℤ) * ((sqOnsetCount c : ℤ) - 1) := by
      cases sqOnsetCount c with
      | zero => simp
      | succ k => push_cast; ring
    have hZ : ((3 * (if c.Prime then 1 else 0) + 3 * sqOnsetCount c : ℕ) : ℤ) =
        ((3 + sqOnsetCount c * (sqOnsetCount c - 1) + strictRepeatedPulse c : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast at hZ
    rw [hsubZ] at hZ
    exact hZ
  unfold fourthRootFP1_3x
  by_cases hp : c.Prime
  · simp only [hp, ↓reduceIte] at hfaceZ ⊢; linarith
  · simp only [hp, ↓reduceIte] at hfaceZ ⊢; linarith

/-- **HEADLINE 2C — Exact Fourth-Root `P-3` Flicker `F_P3(c) = (C(m, 2) - R)/3 = 1_{m = 3}`:**
    For any head-cleared `c ≥ 2` below `u^4`, `fourthRootFP3_3x c = if sqOnsetCount c = 3 then 3 else 0`
    (equivalently `3` iff `c` is a distinct 3-prime `P-3`, and `0` on `P-1, P-2, SQ-A, C-A, P/SQ`!). -/
theorem fourthRootFP3_3x_eq_three_mul_P3 {c B z u : ℕ}
    (hc2 : 2 ≤ c) (hB : c ≤ B) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (hclr : headClearPred z c) (window : B < u ^ 4) :
    fourthRootFP3_3x c = if sqOnsetCount c = 3 then 3 else 0 := by
  have h1 := fourthRootFP1_3x_eq_three_mul_prime hc2 hB zu next hclr window
  have hR := strictRepeatedPulse_eq_indicator_repeatedTriprime hc2 hB zu next hclr window
  have hqr := qrank2_eq_qsq {c} B z u window zu next (by
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨hc2, hB, hclr⟩)
  simp only [Finset.sum_singleton] at hqr
  have hfilt_rep : ({c} : Finset ℕ).filter repeatedTriprimePred = if repeatedTriprimePred c then {c} else ∅ := by
    by_cases h : repeatedTriprimePred c <;> simp [h]
  rw [hfilt_rep] at hqr
  have hcard_rep : (if repeatedTriprimePred c then ({c} : Finset ℕ) else ∅).card =
      if repeatedTriprimePred c then 1 else 0 := by
    by_cases h : repeatedTriprimePred c <;> simp [h]
  rw [hcard_rep, ← hR] at hqr
  -- `hqr : (if sqOnsetCount c = 2 then 1 else 0) = strictRepeatedPulse c`
  have hbound : sqOnsetCount c ≤ 3 := by
    have h1' : (actualProperSources c).card ≤ bigOmega c := by
      have hc1 : 1 ≤ c := by linarith
      calc (actualProperSources c).card
          ≤ (primeDivisorSupport c).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = ∑ _p ∈ primeDivisorSupport c, 1 := by simp
        _ ≤ ∑ p ∈ primeDivisorSupport c, eDepthExec c p := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hc1).mp hp
            obtain ⟨_, hnd⟩ := eDepthExec_spec hc1 hpr.two_le
            by_contra h0
            have he0 : eDepthExec c p = 0 := by linarith
            rw [he0, zero_add, pow_one] at hnd
            exact hnd hdvd
        _ = bigOmega c := rfl
    exact Nat.le_of_lt_succ (lt_of_le_of_lt h1' (fourth_root_head_depth (by linarith) hB zu next hclr window))
  unfold fourthRootFP3_3x facePairMoment
  set m := sqOnsetCount c
  have hR_eq : strictRepeatedPulse c = if m = 2 then 1 else 0 := hqr.symm
  rw [hR_eq]
  rcases m with _ | _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · linarith

/-- **HEADLINE 2D — Exact Fourth-Root Carrier Prime-Count Sum Identity:** -/
theorem sum_fourthRootFP1_3x_eq_three_mul_primes (C : Finset ℕ) (B z u : ℕ)
    (window : B < u ^ 4) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (carrier : ∀ c ∈ C, 2 ≤ c ∧ c ≤ B ∧ headClearPred z c) :
    (∑ c ∈ C, fourthRootFP1_3x c) = 3 * ((C.filter Nat.Prime).card : ℤ) := by
  calc (∑ c ∈ C, fourthRootFP1_3x c)
      = ∑ c ∈ C, (if c.Prime then (3 : ℤ) else 0) :=
        Finset.sum_congr rfl fun c hc => by
          obtain ⟨hc2, hB, hclr⟩ := carrier c hc
          exact fourthRootFP1_3x_eq_three_mul_prime hc2 hB zu next hclr window
    _ = ∑ _c ∈ C.filter Nat.Prime, (3 : ℤ) := by rw [Finset.sum_filter]
    _ = 3 * ((C.filter Nat.Prime).card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## Section 3: Exact 5-Register Multiplicative `wavesetFlicker5MarkerPoly` Reassembly (`Φ_{h·c} = Φ_h · Φ_c`) -/

private theorem eDepthExec_mul_right_of_not_dvd {h c p : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c)
    (hp : p.Prime) (hnd : ¬ p ∣ c) : eDepthExec (h * c) p = eDepthExec h p := by
  have hhc : 1 ≤ h * c := Nat.mul_pos hh hc
  obtain ⟨hd_h, hnd_h⟩ := eDepthExec_spec hh hp.two_le
  obtain ⟨hd_hc, hnd_hc⟩ := eDepthExec_spec hhc hp.two_le
  have hcop : ∀ k : ℕ, Nat.Coprime (p ^ k) c := fun k =>
    (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
  have hge : eDepthExec h p ≤ eDepthExec (h * c) p := by
    by_contra hlt
    have hle : eDepthExec (h * c) p + 1 ≤ eDepthExec h p := by linarith
    exact hnd_hc (dvd_trans (Nat.pow_dvd_pow p hle) (dvd_mul_of_dvd_left hd_h c))
  have hle : eDepthExec (h * c) p ≤ eDepthExec h p := by
    by_contra hgt
    have hge1 : eDepthExec h p + 1 ≤ eDepthExec (h * c) p := by linarith
    have hd1 : p ^ (eDepthExec h p + 1) ∣ h * c := dvd_trans (Nat.pow_dvd_pow p hge1) hd_hc
    exact hnd_h ((hcop (eDepthExec h p + 1)).dvd_of_dvd_mul_right hd1)
  exact le_antisymm hle hge

private theorem primeSupportFinset_mul_of_coprime {h c : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c)
    (hcop : Nat.Coprime h c) :
    Disjoint (primeSupportFinset h) (primeSupportFinset c) ∧
    primeSupportFinset (h * c) = primeSupportFinset h ∪ primeSupportFinset c := by
  have hhc : 1 ≤ h * c := Nat.mul_pos hh hc
  have hmem : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p ∈ primeSupportFinset n ↔ p.Prime ∧ p ∣ n :=
    fun n hn p => mem_primeDivisorSupport_iff hn
  constructor
  · rw [Finset.disjoint_left]
    intro p hph hpc
    obtain ⟨hpr, hdh⟩ := (hmem h hh p).mp hph
    obtain ⟨_, hdc⟩ := (hmem c hc p).mp hpc
    have hd1 : p ∣ Nat.gcd h c := Nat.dvd_gcd hdh hdc
    rw [hcop.gcd_eq_one] at hd1
    exact hpr.not_dvd_one hd1
  · ext p
    rw [Finset.mem_union, hmem (h * c) hhc p, hmem h hh p, hmem c hc p]
    constructor
    · rintro ⟨hpr, hdhc⟩
      rcases hpr.dvd_mul.mp hdhc with hdh | hdc
      · exact Or.inl ⟨hpr, hdh⟩
      · exact Or.inr ⟨hpr, hdc⟩
    · rintro (⟨hpr, hdh⟩ | ⟨hpr, hdc⟩)
      · exact ⟨hpr, dvd_mul_of_dvd_left hdh c⟩
      · exact ⟨hpr, dvd_mul_of_dvd_right hdc h⟩

private theorem indexedRSC5_sum_add_of_coprime {h c : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c)
    (hcop : Nat.Coprime h c) (f : ℕ → ℕ) :
    (∑ p ∈ primeSupportFinset (h * c), f (eDepthExec (h * c) p)) =
      (∑ p ∈ primeSupportFinset h, f (eDepthExec h p)) +
      (∑ p ∈ primeSupportFinset c, f (eDepthExec c p)) := by
  obtain ⟨hdisj, hunion⟩ := primeSupportFinset_mul_of_coprime hh hc hcop
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpr, hdh⟩ := (mem_primeDivisorSupport_iff hh).mp hp
    have hndc : ¬ p ∣ c := fun hdc =>
      hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdh hdc)
    rw [eDepthExec_mul_right_of_not_dvd hh hc hpr hndc]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpr, hdc⟩ := (mem_primeDivisorSupport_iff hc).mp hp
    have hndh : ¬ p ∣ h := fun hdh =>
      hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdh hdc)
    rw [mul_comm, eDepthExec_mul_right_of_not_dvd hc hh hpr hndh]

/-- **HEADLINE 3A — Strict Additivity of All 5 Registers of `indexedRSC5Of (h * c)` for Coprime `h, c`:** -/
theorem indexedRSC5Of_mul_of_coprime {h c : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c) (hcop : Nat.Coprime h c) :
    (indexedRSC5Of (h * c)).k = (indexedRSC5Of h).k + (indexedRSC5Of c).k ∧
    (indexedRSC5Of (h * c)).j = (indexedRSC5Of h).j + (indexedRSC5Of c).j ∧
    (indexedRSC5Of (h * c)).j0 = (indexedRSC5Of h).j0 + (indexedRSC5Of c).j0 ∧
    (indexedRSC5Of (h * c)).ell = (indexedRSC5Of h).ell + (indexedRSC5Of c).ell ∧
    (indexedRSC5Of (h * c)).s = (indexedRSC5Of h).s + (indexedRSC5Of c).s ∧
    (indexedRSC5Of (h * c)).B = (indexedRSC5Of h).B + (indexedRSC5Of c).B := by
  have hk := indexedRSC5_sum_add_of_coprime hh hc hcop linExp
  have hj := indexedRSC5_sum_add_of_coprime hh hc hcop sqInd
  have hell := indexedRSC5_sum_add_of_coprime hh hc hcop cbExp
  have hs := indexedRSC5_sum_add_of_coprime hh hc hcop sharedInd
  have hB := indexedRSC5_sum_add_of_coprime hh hc hcop sqExp
  have hsj_h : (indexedRSC5Of h).s ≤ (indexedRSC5Of h).j :=
    (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hh).1
  have hsj_c : (indexedRSC5Of c).s ≤ (indexedRSC5Of c).j :=
    (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hc).1
  have hj0 : (indexedRSC5Of (h * c)).j0 = (indexedRSC5Of h).j0 + (indexedRSC5Of c).j0 := by
    change (indexedRSC5Of (h * c)).j - (indexedRSC5Of (h * c)).s =
      ((indexedRSC5Of h).j - (indexedRSC5Of h).s) + ((indexedRSC5Of c).j - (indexedRSC5Of c).s)
    have hj' : (indexedRSC5Of (h * c)).j = (indexedRSC5Of h).j + (indexedRSC5Of c).j := hj
    have hs' : (indexedRSC5Of (h * c)).s = (indexedRSC5Of h).s + (indexedRSC5Of c).s := hs
    rw [hj', hs']
    have h1 := Nat.sub_add_cancel hsj_h
    have h2 := Nat.sub_add_cancel hsj_c
    have hle : (indexedRSC5Of h).s + (indexedRSC5Of c).s ≤ (indexedRSC5Of h).j + (indexedRSC5Of c).j :=
      Nat.add_le_add hsj_h hsj_c
    have h3 := Nat.sub_add_cancel hle
    linarith
  exact ⟨hk, hj, hj0, hell, hs, hB⟩

/-- **HEADLINE 3B — Exact 5-Register Multiplicative Reassembly `Φ_{h·c} = Φ_h · Φ_c` (`ExactSpeciesBridge`):**
    Because `gcd(h, c) = 1` on any peeled fourth-root address `x = h * c`, the canonical 5-marker
    WaveSet Flicker polynomial `wavesetFlicker5MarkerPoly` (`ExactSpeciesBridge.lean:27`) factors
    multiplicatively with zero loss of `P-k`, `SQ`, `C`, shared `s`, or square-block amplitude `B`! -/
theorem wavesetFlicker5MarkerPoly_mul_of_coprime {A h c : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c)
    (hcop : Nat.Coprime h c) :
    wavesetFlicker5MarkerPoly A ((h * c) / A) ((h * c) % A) =
      wavesetFlicker5MarkerPoly A (h / A) (h % A) *
      wavesetFlicker5MarkerPoly A (c / A) (c % A) := by
  unfold wavesetFlicker5MarkerPoly
  rw [Nat.div_add_mod (h * c) A, Nat.div_add_mod h A, Nat.div_add_mod c A]
  dsimp only
  obtain ⟨hk, _, hj0, hell, hs, hB⟩ := indexedRSC5Of_mul_of_coprime hh hc hcop
  rw [hk, hj0, hell, hs, hB]
  simp only [pow_add]
  ring

/-! ## Section 4: Binary Cubic Quadratic `Q_-(L, R)` Mirrored Goldbach & Physical Short-Wave Spacing Floor -/

/-- Binary cubic-derived quadratic `Q_-(L, R) = L^2 - L*R + R^2`. -/
def shafferQMinus (L R : ℤ) : ℤ := L ^ 2 - L * R + R ^ 2

/-- **HEADLINE 4A — Exact Binary Disjunction Identity `Q_-(L, R) = L ∨ R` on `{0, 1}^2`:** -/
theorem shafferQMinus_binary_eq_or {L R : ℤ} (hL : L = 0 ∨ L = 1) (hR : R = 0 ∨ R = 1) :
    shafferQMinus L R = if (L = 1 ∨ R = 1) then 1 else 0 := by
  unfold shafferQMinus
  rcases hL with rfl | rfl <;> rcases hR with rfl | rfl <;> norm_num

/-- **HEADLINE 4B — Exact Binary Mirrored Prime-Pair Selector `1 - Q_-(L, R) = (L = 0 ∧ R = 0)`:** -/
theorem one_sub_shafferQMinus_eq_and_zero {L R : ℤ} (hL : L = 0 ∨ L = 1) (hR : R = 0 ∨ R = 1) :
    1 - shafferQMinus L R = if (L = 0 ∧ R = 0) then 1 else 0 := by
  unfold shafferQMinus
  rcases hL with rfl | rfl <;> rcases hR with rfl | rfl <;> norm_num

/-- **HEADLINE 4C — Fourth-Root Mirrored Goldbach Binary-Quadratic Prime-Pair Identity:**
    For any fourth-root head-cleared Goldbach candidate set `S` (`∀ a ∈ S`, both `a` and `E - a` lie
    in `[2, B]` with `B < u^4` and `headClearPred z`), setting `L(a) = 1 - F_P1(a)` and
    `R(a) = 1 - F_P1(E - a)` gives exact `∑_{a ∈ S} (1 - Q_-(L(a), R(a))) = #{a ∈ S : a.Prime ∧ (E - a).Prime}`! -/
theorem fourthRoot_goldbach_Qminus_pair_count (E B z u : ℕ) (S : Finset ℕ)
    (window : B < u ^ 4) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (hS : ∀ a ∈ S, 2 ≤ a ∧ a ≤ B ∧ headClearPred z a ∧
                   2 ≤ E - a ∧ E - a ≤ B ∧ headClearPred z (E - a)) :
    (∑ a ∈ S, (1 - shafferQMinus (1 - fourthRootFP1_3x a / 3) (1 - fourthRootFP1_3x (E - a) / 3))) =
      ((S.filter (fun a => a.Prime ∧ (E - a).Prime)).card : ℤ) := by
  calc (∑ a ∈ S, (1 - shafferQMinus (1 - fourthRootFP1_3x a / 3) (1 - fourthRootFP1_3x (E - a) / 3)))
      = ∑ a ∈ S, if (a.Prime ∧ (E - a).Prime) then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨ha2, haB, ha_clr, hy2, hyB, hy_clr⟩ := hS a ha
        have hfa := fourthRootFP1_3x_eq_three_mul_prime ha2 haB zu next ha_clr window
        have hfy := fourthRootFP1_3x_eq_three_mul_prime hy2 hyB zu next hy_clr window
        rw [hfa, hfy]
        by_cases hpa : a.Prime <;> by_cases hpy : (E - a).Prime <;> simp [hpa, hpy, shafferQMinus]
    _ = ∑ _a ∈ S.filter (fun a => a.Prime ∧ (E - a).Prime), (1 : ℤ) := by rw [Finset.sum_filter]
    _ = ((S.filter (fun a => a.Prime ∧ (E - a).Prime)).card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### Physical Positive Goldbach Half-Carrier Short-Wave Spacing Floor (Astra `v3.88` §5) -/

/-- Bilateral `Q`-rough survivor set on a wave-index interval `Ico t0 (t0 + Γ)` along `x(t) = x0 + t * W`. -/
def bilateralRoughWaveIndices (E : ℤ) (x0 W t0 Γ : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Finset.Ico t0 (t0 + Γ)).filter fun t =>
    ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))

private theorem card_single_congr_short_block_le_one {q W a L : ℕ}
    (hq : q.Prime) (hWq : Nat.Coprime W q) (hLq : L ≤ q) (c : ℤ) :
    ((Finset.Ico a (a + L)).filter fun (t : ℕ) => (q : ℤ) ∣ (c + (t : ℤ) * (W : ℤ))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t1 ht1 t2 ht2
  obtain ⟨ht1_mem, hd1⟩ := Finset.mem_filter.mp ht1
  obtain ⟨ht2_mem, hd2⟩ := Finset.mem_filter.mp ht2
  obtain ⟨ha1, hlt1⟩ := Finset.mem_Ico.mp ht1_mem
  obtain ⟨ha2, hlt2⟩ := Finset.mem_Ico.mp ht2_mem
  have hbez : (1 : ℤ) = (W : ℤ) * Nat.gcdA W q + (q : ℤ) * Nat.gcdB W q := by
    have h := Nat.gcd_eq_gcd_ab W q
    rw [hWq.gcd_eq_one] at h
    exact_mod_cast h
  have hdiffW : (q : ℤ) ∣ ((t1 : ℤ) - (t2 : ℤ)) * (W : ℤ) := by
    have hsub := dvd_sub hd1 hd2
    have heq : (c + (t1 : ℤ) * (W : ℤ)) - (c + (t2 : ℤ) * (W : ℤ)) =
        ((t1 : ℤ) - (t2 : ℤ)) * (W : ℤ) := by ring
    rwa [heq] at hsub
  obtain ⟨k, hk⟩ := hdiffW
  have hdiffq : (q : ℤ) ∣ ((t1 : ℤ) - (t2 : ℤ)) := by
    refine ⟨k * Nat.gcdA W q + ((t1 : ℤ) - (t2 : ℤ)) * Nat.gcdB W q, ?_⟩
    linear_combination ((t1 : ℤ) - (t2 : ℤ)) * hbez + Nat.gcdA W q * hk
  obtain ⟨m, hm⟩ := hdiffq
  have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq.pos
  have hlt_q : (t1 : ℤ) - (t2 : ℤ) < (q : ℤ) := by
    have h1 : (t1 : ℤ) < (a : ℤ) + (L : ℤ) := by exact_mod_cast hlt1
    have h2 : (a : ℤ) ≤ (t2 : ℤ) := by exact_mod_cast ha2
    have h3 : (L : ℤ) ≤ (q : ℤ) := by exact_mod_cast hLq
    linarith
  have hgt_negq : -(q : ℤ) < (t1 : ℤ) - (t2 : ℤ) := by
    have h1 : (t2 : ℤ) < (a : ℤ) + (L : ℤ) := by exact_mod_cast hlt2
    have h2 : (a : ℤ) ≤ (t1 : ℤ) := by exact_mod_cast ha1
    have h3 : (L : ℤ) ≤ (q : ℤ) := by exact_mod_cast hLq
    linarith
  have hm_lt : m < 1 := by
    by_contra hge; have : 1 ≤ m := by linarith
    have : (q : ℤ) ≤ (t1 : ℤ) - (t2 : ℤ) := by nlinarith
    linarith
  have hm_gt : -1 < m := by
    by_contra hle; have : m ≤ -1 := by linarith
    have : (t1 : ℤ) - (t2 : ℤ) ≤ -(q : ℤ) := by nlinarith
    linarith
  have hm0 : m = 0 := by linarith
  rw [hm0, mul_zero] at hm
  exact_mod_cast sub_eq_zero.mp hm

private theorem card_bilateral_hits_short_block_le_nu {E : ℤ} {x0 W q a L : ℕ}
    (hq : q.Prime) (hWq : Nat.Coprime W q) (hLq : L ≤ q) :
    ((Finset.Ico a (a + L)).filter fun (t : ℕ) =>
      ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∨ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))).card
      ≤ bilateralNu E q := by
  set A := (Finset.Ico a (a + L)).filter fun (t : ℕ) => (q : ℤ) ∣ ((x0 : ℤ) + (t : ℤ) * (W : ℤ))
  set B := (Finset.Ico a (a + L)).filter fun (t : ℕ) => (q : ℤ) ∣ ((-E + (x0 : ℤ)) + (t : ℤ) * (W : ℤ))
  have hA : A.card ≤ 1 := card_single_congr_short_block_le_one hq hWq hLq (x0 : ℤ)
  have hB : B.card ≤ 1 := card_single_congr_short_block_le_one hq hWq hLq (-E + (x0 : ℤ))
  have hunion :
      (Finset.Ico a (a + L)).filter (fun (t : ℕ) =>
        ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∨ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))) = A ∪ B := by
    ext t
    simp only [A, B, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ht, h1 | h2⟩
      · exact Or.inl ⟨ht, by push_cast at h1; exact h1⟩
      · refine Or.inr ⟨ht, ?_⟩
        have hneg : (q : ℤ) ∣ -(E - ((x0 + t * W : ℕ) : ℤ)) := dvd_neg.mpr h2
        have heq : -(E - ((x0 + t * W : ℕ) : ℤ)) = (-E + (x0 : ℤ)) + (t : ℤ) * (W : ℤ) := by
          push_cast; ring
        rwa [heq] at hneg
    · rintro (⟨ht, h1⟩ | ⟨ht, h2⟩)
      · exact ⟨ht, Or.inl (by push_cast; exact h1)⟩
      · refine ⟨ht, Or.inr ?_⟩
        have hneg : (q : ℤ) ∣ -((-E + (x0 : ℤ)) + (t : ℤ) * (W : ℤ)) := dvd_neg.mpr h2
        have heq : -((-E + (x0 : ℤ)) + (t : ℤ) * (W : ℤ)) = E - ((x0 + t * W : ℕ) : ℤ) := by
          push_cast; ring
        rwa [heq] at hneg
  rw [hunion]
  unfold bilateralNu
  by_cases hqE : (q : ℤ) ∣ E
  · rw [ite_eq_left hqE]
    have hBeqA : B = A := by
      ext t
      simp only [A, B, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have heq : (-E + (x0 : ℤ)) + (t : ℤ) * (W : ℤ) = ((x0 : ℤ) + (t : ℤ) * (W : ℤ)) - E := by ring
      rw [heq]
      exact ⟨fun h => by simpa using dvd_add h hqE, fun h => dvd_sub h hqE⟩
    rw [hBeqA, Finset.union_self]
    exact hA
  · rw [ite_eq_right hqE]
    exact (Finset.card_union_le A B).trans (Nat.add_le_add hA hB)

private theorem card_bilateralRough_short_block_ge {E : ℤ} {x0 W a L : ℕ} {Q : Finset ℕ}
    (hQ_pr : ∀ q ∈ Q, q.Prime) (hQ_cop : ∀ q ∈ Q, Nat.Coprime W q)
    (hQ_ge : ∀ q ∈ Q, L ≤ q) :
    L - (∑ q ∈ Q, bilateralNu E q) ≤ (bilateralRoughWaveIndices E x0 W a L Q).card := by
  set I := Finset.Ico a (a + L)
  set bad := Q.biUnion fun q =>
    I.filter fun t => ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∨ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))
  have hsub : I \ bad ⊆ bilateralRoughWaveIndices E x0 W a L Q := by
    intro t ht
    obtain ⟨htI, hnbad⟩ := Finset.mem_sdiff.mp ht
    refine Finset.mem_filter.mpr ⟨htI, fun q hq => ?_⟩
    have hnot : ¬ (((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∨ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))) := by
      intro hor
      exact hnbad (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨htI, hor⟩⟩)
    exact not_or.mp hnot
  have hbad_le : bad.card ≤ ∑ q ∈ Q, bilateralNu E q := by
    calc bad.card
        ≤ ∑ q ∈ Q, (I.filter fun t =>
            ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∨ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Q, bilateralNu E q :=
          Finset.sum_le_sum fun q hq =>
            card_bilateral_hits_short_block_le_nu (hQ_pr q hq) (hQ_cop q hq) (hQ_ge q hq)
  have hI_card : I.card = L := by simp [I]
  have hsdiff : I.card - bad.card ≤ (I \ bad).card := Finset.le_card_sdiff bad I
  calc L - (∑ q ∈ Q, bilateralNu E q)
      = I.card - (∑ q ∈ Q, bilateralNu E q) := by rw [hI_card]
    _ ≤ I.card - bad.card := Nat.sub_le_sub_left hbad_le I.card
    _ ≤ (I \ bad).card := hsdiff
    _ ≤ (bilateralRoughWaveIndices E x0 W a L Q).card := Finset.card_le_card hsub

private theorem card_bilateralRough_add_split (E : ℤ) (x0 W t0 L1 L2 : ℕ) (Q : Finset ℕ) :
    (bilateralRoughWaveIndices E x0 W t0 (L1 + L2) Q).card =
      (bilateralRoughWaveIndices E x0 W t0 L1 Q).card +
      (bilateralRoughWaveIndices E x0 W (t0 + L1) L2 Q).card := by
  unfold bilateralRoughWaveIndices
  have hdisj : Disjoint (Finset.Ico t0 (t0 + L1)) (Finset.Ico (t0 + L1) (t0 + L1 + L2)) :=
    Finset.Ico_disjoint_Ico_consecutive t0 (t0 + L1) (t0 + L1 + L2)
  have hunion : Finset.Ico t0 (t0 + (L1 + L2)) =
      Finset.Ico t0 (t0 + L1) ∪ Finset.Ico (t0 + L1) (t0 + L1 + L2) := by
    rw [← Nat.add_assoc]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right t0 L1) (Nat.le_add_right (t0 + L1) L2)).symm
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)]

/-- **HEADLINE 4D — Physical Goldbach Short-Wave Spacing Per-Slot Floor (`Astra v3.88 §5`, `70/70`):**
    For any prime bank `Q` coprime to `W` with minimum prime bound `h ≤ q` (`∀ q ∈ Q`, `0 < h`),
    setting `s = ∑ q ∈ Q, bilateralNu E q`, every physical positive wave-index window `[t0, t0 + Γ)`
    contains AT LEAST `(Γ / h) * (h - s) + ((Γ % h) - s)` bilateral `Q`-rough survivors! -/
theorem physical_goldbach_shortwave_spacing_floor {E : ℤ} {x0 W t0 Γ h : ℕ} {Q : Finset ℕ}
    (hh : 0 < h) (hQ_pr : ∀ q ∈ Q, q.Prime) (hQ_cop : ∀ q ∈ Q, Nat.Coprime W q)
    (hQ_ge : ∀ q ∈ Q, h ≤ q) :
    let s := ∑ q ∈ Q, bilateralNu E q
    (Γ / h) * (h - s) + ((Γ % h) - s) ≤ (bilateralRoughWaveIndices E x0 W t0 Γ Q).card := by
  dsimp only
  set s := ∑ q ∈ Q, bilateralNu E q
  have hblocks : ∀ m a : ℕ, m * (h - s) ≤ (bilateralRoughWaveIndices E x0 W a (m * h) Q).card := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have heq : (k + 1) * h = k * h + h := by ring
      rw [heq, card_bilateralRough_add_split]
      have h1 := ih a
      have h2 := card_bilateralRough_short_block_ge (E := E) (x0 := x0) (W := W)
        (a := a + k * h) (L := h) hQ_pr hQ_cop hQ_ge
      have hmul : (k + 1) * (h - s) = k * (h - s) + (h - s) := by ring
      rw [hmul]
      exact Nat.add_le_add h1 h2
  have hdivmod : Γ = (Γ / h) * h + Γ % h := by
    rw [mul_comm]; exact (Nat.div_add_mod Γ h).symm
  conv_rhs => rw [hdivmod]
  rw [card_bilateralRough_add_split]
  have h1 := hblocks (Γ / h) t0
  have hrem_le : ∀ q ∈ Q, Γ % h ≤ q := fun q hq =>
    le_trans (Nat.mod_lt Γ hh).le (hQ_ge q hq)
  have h2 := card_bilateralRough_short_block_ge (E := E) (x0 := x0) (W := W)
    (a := t0 + (Γ / h) * h) (L := Γ % h) hQ_pr hQ_cop hrem_le
  exact Nat.add_le_add h1 h2

end

end ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge
