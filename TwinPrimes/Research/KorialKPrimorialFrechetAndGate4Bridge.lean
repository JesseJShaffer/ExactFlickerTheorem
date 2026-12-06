import Topologies.Domains.ExactExponentDomains_PrimeEx
import ExactSpecies.RSC_canonicalDefinitions
import Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
import Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
import TwinPrimes.SignedPolignacTwinBridge
import TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.KorialKPrimorialFrechetAndGate4Bridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff primeDivisorSupport)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (nativePrimeAt)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
  (fromSquareAbsorberPair toSquareAbsorberPair)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of)
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
  (mod30WheelLanes)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
  (signedOMCComplement)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
  (isRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AllKReciprocityNewtonSpeciesAndCollapsingOnset
  (sqFreePart sqRootPart)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
  (primorialProd primorialProd_four_eq_210 korialPrimeProd
    joint_Xk_reciprocity_primorial_and_squareAbsorber_horizon)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
  (physical_quotient_frechet_partition_and_refinement frechet_floor_refinement_monotone
    guarded_two_prime_kill_distribution)
open ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge
  (postBangZeroNegSqStruckLanes twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync)
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
  (twinAutocorrForbiddenCount harmonicBothOpenInd slidingWindowCount)
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
  (IsDiscreteQuadChar)
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SingleHitChernoffContraction
  (singleHitZeroDesertChernoffNum)
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
  (IsPrimeQuadChar)
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld
  (charFTDMLiveChannels
    gate3b_gate4_korial3_origin_pinned_twin_survival_bridge
    gate4_character_ftdm_exponential_chernoff_origin_weld)

attribute [local instance 10] Classical.propDecidable

/-!
# `R14` — All-`k` Korial-`k` Wings, `P₄# = 210` Fréchet Partitions & Gate 4 Origin Welds

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports, zero prohibited
tactics or kernel limit overrides):

1. **All-`k` Korial-`k` Wing (`[q^(k-1), q^k)`) Exact `Ω` / `ω` & `#024` Absorber Partition:**
   - Bridges computable `bigOmega n` (`Topologies.Domains.ExactExponentDomains_PrimeEx`) with
     `n.factorization.sum (fun _ e => e)` on every `z`-rough carrier `n`, establishing exact
     prime/composite trichotomy `(if n.Prime then bigOmega n = 1 else 2 ≤ bigOmega n) ∧ bigOmega n < k`,
     joint distinct-contributor cap `n.primeFactors.card ≤ min (k - 1) r`, and `#024` round-trip.
2. **`#149` `8/8` Mod-30 Square Immunity & Twin Model-B `r = -1` Cancellation:**
   - Wraps `twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync` and proves pure-`ℚ`
     `twinModelBRankWeight (-1)` mirrored annihilation of every pair with a powered `x²` factor.
3. **`P₄# = 210` Mod-210 Coprime (`48`) & Twin-Admissible (`15`) Partitions + Batch 14 Fréchet:**
   - Proves exact CRT bijections `(range 210).filter (Coprime · 210)` (`card = 48`) and
     twin-admissible `(range 210).filter (Coprime · 210 ∧ Coprime (· + 2) 210)` (`card = 15`),
     linked directly to Batch 14's `physical_quotient_frechet_partition_and_refinement` at `cellW = 210`.
4. **Gate 4 (`R13a→R13b`) Origin-Pinned & Exponential Chernoff Welds:**
   - Combines `gate3b_gate4_korial3_origin_pinned_twin_survival_bridge` and
     `gate4_character_ftdm_exponential_chernoff_origin_weld`.
-/

-- ============================================================================
-- Section 1: All-`k` Korial-`k` Wing (`Ω < k`) & `#024` Absorber Partition
-- ============================================================================

private theorem primeDivisorSupport_eq_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    primeDivisorSupport n = n.primeFactors := by
  ext p
  rw [mem_primeDivisorSupport_iff hn, Nat.mem_primeFactors]
  have hn0 : n ≠ 0 := by linarith
  exact ⟨fun ⟨hp, hd⟩ => ⟨hp, hd, hn0⟩, fun ⟨hp, hd, _⟩ => ⟨hp, hd⟩⟩

private theorem eDepthExec_eq_factorization {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) :
    eDepthExec n p = n.factorization p := by
  have hn0 : n ≠ 0 := by linarith
  obtain ⟨hd, hnot⟩ := eDepthExec_spec hn hp.two_le
  have hle : eDepthExec n p ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn0).mp hd
  have hnot_le : ¬ (eDepthExec n p + 1 ≤ n.factorization p) := fun h =>
    hnot ((hp.pow_dvd_iff_le_factorization hn0).mpr h)
  linarith

theorem bigOmega_eq_factorization_sum {n : ℕ} (hn : 1 ≤ n) :
    bigOmega n = n.factorization.sum (fun _ e => e) := by
  unfold bigOmega Finsupp.sum
  rw [primeDivisorSupport_eq_primeFactors hn, Nat.support_factorization n]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact eDepthExec_eq_factorization hn (Nat.prime_of_mem_primeFactors hp)

private theorem two_le_factorization_sum_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    2 ≤ n.factorization.sum (fun _ e => e) := by
  set p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  set m := n / p
  have hm_eq : n = p * m := (Nat.mul_div_cancel' hpdvd).symm
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by linarith) hpdvd) hp.pos
      linarith
    rw [hm1, mul_one] at hm_eq
    exact hnp (hm_eq ▸ hp)
  set q := m.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by linarith)
  have hqdvd : q ∣ m := Nat.minFac_dvd m
  have hn0 : n ≠ 0 := by linarith
  by_cases hpq : p = q
  · have hpp : p ^ 2 ∣ n := by
      rw [hm_eq, sq, hpq]
      exact mul_dvd_mul_left q hqdvd
    have hfp : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hpp
    have hp_supp : p ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩
    have hle := Finset.single_le_sum (f := fun x => n.factorization x) (fun _ _ => Nat.zero_le _) hp_supp
    unfold Finsupp.sum
    exact le_trans hfp hle
  · have hq_n : q ∣ n := dvd_trans hqdvd ⟨p, by rw [hm_eq, mul_comm]⟩
    have hp_supp : p ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩
    have hq_supp : q ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hq, hq_n, hn0⟩
    have hp_pos : 1 ≤ n.factorization p := by
      have h1 : p ^ 1 ∣ n := by simpa using hpdvd
      exact (hp.pow_dvd_iff_le_factorization hn0).mp h1
    have hq_pos : 1 ≤ n.factorization q := by
      have h1 : q ^ 1 ∣ n := by simpa using hq_n
      exact (hq.pow_dvd_iff_le_factorization hn0).mp h1
    have hpair_sub : ({p, q} : Finset ℕ) ⊆ n.factorization.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_pair :
        ∑ x ∈ ({p, q} : Finset ℕ), n.factorization x ≤ n.factorization.sum (fun _ e => e) := by
      unfold Finsupp.sum
      exact Finset.sum_le_sum_of_subset hpair_sub
    rw [Finset.sum_pair hpq] at hsum_pair
    linarith

/-- **All-`k` Korial-`k` Wing (`[q^(k-1), q^k)`) Exact `Ω` / `ω` & `#024` Absorber Partition:**
    On any `z`-rough carrier `n ≥ 2` satisfying `n < (z + 1)^k` and `n < korialPrimeProd m (r + 1)`
    with `nativePrimeAt m ≤ z + 1`:
    1. `bigOmega n = n.factorization.sum (fun _ e => e)`;
    2. Prime points carry `bigOmega n = 1` and composite obstruction points satisfy `2 ≤ bigOmega n < k`;
    3. Distinct contributor count is tightly capped by `n.primeFactors.card ≤ min (k - 1) r`;
    4. Every prime valuation satisfies `n.factorization p < k`, and `#024` `sqFreePart * sqRootPart^2 = n`
       round-trips losslessly. -/
theorem korialK_rough_wing_exact_omega_and_bigOmega_partition
    {k m r z n : ℕ} (_hk : 2 ≤ k) (hn : 2 ≤ n)
    (hrough : isRough z n) (hz : nativePrimeAt m ≤ z + 1)
    (h_rec_k : n < (z + 1) ^ k) (h_kor_r : n < korialPrimeProd m (r + 1)) :
    bigOmega n = n.factorization.sum (fun _ e => e) ∧
    (if n.Prime then bigOmega n = 1 else 2 ≤ bigOmega n) ∧
    bigOmega n < k ∧
    n.primeFactors.card ≤ min (k - 1) r ∧
    (∀ p : ℕ, n.factorization p < k) ∧
    sqFreePart n * sqRootPart n ^ 2 = n ∧
    Squarefree (sqFreePart n) ∧
    (let p3 := fromSquareAbsorberPair (sqFreePart n) (sqRootPart n);
      toSquareAbsorberPair p3.1 p3.2.1 p3.2.2 = (sqFreePart n, sqRootPart n)) := by
  have hn1 : 1 ≤ n := by linarith
  have hbo := bigOmega_eq_factorization_sum hn1
  have hjoint := joint_Xk_reciprocity_primorial_and_squareAbsorber_horizon hn1 hrough hz h_rec_k h_kor_r
  have hbo_lt : bigOmega n < k := hbo ▸ hjoint.1
  have homega_le_bo : n.primeFactors.card ≤ bigOmega n := by
    rw [hbo]
    have hcard_sum : n.primeFactors.card = ∑ _p ∈ n.factorization.support, 1 := by
      rw [Nat.support_factorization, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard_sum]
    unfold Finsupp.sum
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.support_factorization] at hp
    have hn0 : n ≠ 0 := by linarith
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ^ 1 ∣ n := by simpa using Nat.dvd_of_mem_primeFactors hp
    exact (hp_pr.pow_dvd_iff_le_factorization hn0).mp hp_dvd
  have hcard_min : n.primeFactors.card ≤ min (k - 1) r :=
    le_min (Nat.le_sub_of_add_le (Nat.succ_le_of_lt (lt_of_le_of_lt homega_le_bo hbo_lt))) hjoint.2.2.1
  have hclass : if n.Prime then bigOmega n = 1 else 2 ≤ bigOmega n := by
    by_cases hpr : n.Prime
    · simp only [hpr, ↓reduceIte]
      rw [hbo, hpr.factorization]
      simp
    · simp only [hpr, ↓reduceIte]
      rw [hbo]
      exact two_le_factorization_sum_of_not_prime hn hpr
  exact ⟨hbo, hclass, hbo_lt, hcard_min, hjoint.2.1,
    hjoint.2.2.2.1, hjoint.2.2.2.2.1, hjoint.2.2.2.2.2.2.2⟩

-- ============================================================================
-- Section 2: `#149` `8/8` Mod-30 Square Immunity & Twin Model-B `r = -1`
-- ============================================================================

/-- Pure-`ℚ` mirrored Twin Model-B rank weight on `(n, n + 2)`: equals `w n` iff both
    `n` and `n + 2` are squarefree (`B + ℓ = 0`), and `r * w n` whenever either side carries a powered `x²` factor. -/
def twinModelBRankWeight (r : ℚ) (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  (r ^ (if (indexedRSC5Of n).B + (indexedRSC5Of n).ell +
      (indexedRSC5Of (n + 2)).B + (indexedRSC5Of (n + 2)).ell = 0 then 0 else 1)) * w n

/-- **`#149` `8/8` Mod-30 Square Immunity & Twin Model-B `r = -1` Cancellation:**
    1. Summing `twinModelBRankWeight (-1)` and untwisted `w` over any carrier `S` annihilates 100%
       of pairs having a powered `x²`-absorber factor on either `n` or `n + 2`, leaving `2 ×` the
       strictly squarefree-pair sum;
    2. Bundles `#149` (`twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync`): `8/8` Mod-30 lanes
       survive post-`!0` `(-T²)` obstruction (`E = 2`), plus exact OMC divisor sync `d ∣ 2 - p₁ ↔ d ∣ 2`. -/
theorem twin_corridor_mod30_sqa_immunity_and_modelB_cancellation
    (S : Finset ℕ) (w : ℕ → ℚ) :
    ((∑ n ∈ S, twinModelBRankWeight (-1) w n) + ∑ n ∈ S, w n =
      2 * ∑ n ∈ S.filter (fun n =>
        (indexedRSC5Of n).B + (indexedRSC5Of n).ell +
          (indexedRSC5Of (n + 2)).B + (indexedRSC5Of (n + 2)).ell = 0), w n) ∧
    (mod30WheelLanes \ postBangZeroNegSqStruckLanes 2).card = 8 ∧
    (∀ (p₁ T : ℕ), ((p₁ : ℤ) % 30) ∈ mod30WheelLanes →
      T % 2 ≠ 0 → T % 3 ≠ 0 → T % 5 ≠ 0 →
      signedOMCComplement 2 (p₁ : ℤ) ≠ -((T * T : ℕ) : ℤ)) ∧
    (∀ (p₁ d : ℕ), (d : ℤ) ∣ (p₁ : ℤ) →
      ((d : ℤ) ∣ signedOMCComplement 2 (p₁ : ℤ) ↔ (d : ℤ) ∣ (2 : ℤ))) := by
  have hmodelB : (∑ n ∈ S, twinModelBRankWeight (-1) w n) + ∑ n ∈ S, w n =
      2 * ∑ n ∈ S.filter (fun n =>
        (indexedRSC5Of n).B + (indexedRSC5Of n).ell +
          (indexedRSC5Of (n + 2)).B + (indexedRSC5Of (n + 2)).ell = 0), w n := by
    unfold twinModelBRankWeight
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hBl : (indexedRSC5Of n).B + (indexedRSC5Of n).ell +
        (indexedRSC5Of (n + 2)).B + (indexedRSC5Of (n + 2)).ell = 0
    · simp only [hBl, ↓reduceIte, pow_zero, one_mul]; ring
    · simp only [hBl, ↓reduceIte, pow_one]; ring
  have h149 := twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync
  refine ⟨hmodelB, h149.1, fun p₁ T hp h2 h3 h5 => h149.2.1 p₁ T hp h2 h3 h5,
    fun p₁ d hd => h149.2.2 p₁ d hd⟩

-- ============================================================================
-- Section 3: `P₄# = 210` CRT (`48` Coprime, `15` Admissible) + Batch 14 Fréchet
-- ============================================================================

private def crt210 (a b c d : ℕ) : ℕ :=
  (105 * a + 70 * b + 126 * c + 120 * d) % 210

private lemma crt210_mod2 (a b c d : ℕ) (ha : a < 2) : crt210 a b c d % 2 = a := by
  unfold crt210
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 210),
    show 105 * a + 70 * b + 126 * c + 120 * d = a + 2 * (52 * a + 35 * b + 63 * c + 60 * d) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma crt210_mod3 (a b c d : ℕ) (hb : b < 3) : crt210 a b c d % 3 = b := by
  unfold crt210
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 210),
    show 105 * a + 70 * b + 126 * c + 120 * d = b + 3 * (35 * a + 23 * b + 42 * c + 40 * d) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private lemma crt210_mod5 (a b c d : ℕ) (hc : c < 5) : crt210 a b c d % 5 = c := by
  unfold crt210
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 210),
    show 105 * a + 70 * b + 126 * c + 120 * d = c + 5 * (21 * a + 14 * b + 25 * c + 24 * d) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

private lemma crt210_mod7 (a b c d : ℕ) (hd : d < 7) : crt210 a b c d % 7 = d := by
  unfold crt210
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 210),
    show 105 * a + 70 * b + 126 * c + 120 * d = d + 7 * (15 * a + 10 * b + 18 * c + 17 * d) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

private lemma dvd_sub_of_mod_eq {p r s : ℕ} (hrs : r ≤ s) (hmod : r % p = s % p) : p ∣ s - r :=
  ⟨s / p - r / p, by zify [hrs, Nat.div_le_div_right hrs]; linarith [Nat.div_add_mod s p, Nat.div_add_mod r p]⟩

private lemma eq_of_mod2357_eq {r s : ℕ} (hr : r < 210) (hs : s < 210)
    (h2 : r % 2 = s % 2) (h3 : r % 3 = s % 3) (h5 : r % 5 = s % 5) (h7 : r % 7 = s % 7) :
    r = s := by
  wlog hrs : r ≤ s generalizing r s
  · exact (this hs hr h2.symm h3.symm h5.symm h7.symm (le_of_not_ge hrs)).symm
  have d2 : 2 ∣ s - r := dvd_sub_of_mod_eq hrs h2
  have d3 : 3 ∣ s - r := dvd_sub_of_mod_eq hrs h3
  have d5 : 5 ∣ s - r := dvd_sub_of_mod_eq hrs h5
  have d7 : 7 ∣ s - r := dvd_sub_of_mod_eq hrs h7
  have d23 : 2 * 3 ∣ s - r := (by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd d2 d3
  have d57 : 5 * 7 ∣ s - r := (by norm_num : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd d5 d7
  have d210 : 210 ∣ s - r := by
    simpa [show (2 * 3) * (5 * 7) = 210 by norm_num] using
      (by norm_num : Nat.Coprime (2 * 3) (5 * 7)).mul_dvd_of_dvd_of_dvd d23 d57
  clear hr h2 h3 h5 h7 d2 d3 d5 d7 d23 d57
  by_contra hne
  have hpos : 0 < s - r := Nat.sub_pos_of_lt (lt_of_le_of_ne hrs hne)
  have hle : 210 ≤ s - r := Nat.le_of_dvd hpos d210
  have hsub_le : s - r ≤ s := Nat.sub_le s r
  exact absurd (le_trans hle hsub_le) (not_le_of_gt hs)

private lemma coprime210_iff (r : ℕ) :
    Nat.Coprime r 210 ↔ r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0 := by
  rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num,
    Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  have hf : ∀ p : ℕ, Nat.Prime p → (Nat.Coprime r p ↔ r % p ≠ 0) := fun p hp => by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [hf 2 (by norm_num), hf 3 (by norm_num), hf 5 (by norm_num), hf 7 (by norm_num)]

private lemma crt210_card_eq {P₂ P₃ P₅ P₇ : ℕ → Prop} [DecidablePred P₂] [DecidablePred P₃]
    [DecidablePred P₅] [DecidablePred P₇]
    {P : ℕ → Prop} [DecidablePred P]
    (hiff : ∀ r, P r ↔ P₂ (r % 2) ∧ P₃ (r % 3) ∧ P₅ (r % 5) ∧ P₇ (r % 7)) :
    ((Finset.range 210).filter P).card =
      ((Finset.range 2).filter P₂).card *
      ((Finset.range 3).filter P₃).card *
      ((Finset.range 5).filter P₅).card *
      ((Finset.range 7).filter P₇).card := by
  let S₂ := (Finset.range 2).filter P₂
  let S₃ := (Finset.range 3).filter P₃
  let S₅ := (Finset.range 5).filter P₅
  let S₇ := (Finset.range 7).filter P₇
  have hbij : ((Finset.range 210).filter P).card = (S₂ ×ˢ (S₃ ×ˢ (S₅ ×ˢ S₇))).card := by
    refine Finset.card_bij (fun r _ => (r % 2, r % 3, r % 5, r % 7)) ?_ ?_ ?_
    · intro r hr
      obtain ⟨_, hPr⟩ := Finset.mem_filter.mp hr
      obtain ⟨h2, h3, h5, h7⟩ := (hiff r).mp hPr
      simp only [S₂, S₃, S₅, S₇, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨Nat.mod_lt _ (by norm_num), h2⟩,
        ⟨Nat.mod_lt _ (by norm_num), h3⟩,
        ⟨Nat.mod_lt _ (by norm_num), h5⟩,
        ⟨Nat.mod_lt _ (by norm_num), h7⟩⟩
    · intro r hr s hs heq
      obtain ⟨hr210, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hs210, _⟩ := Finset.mem_filter.mp hs
      have heq1 : r % 2 = s % 2 := congrArg Prod.fst heq
      have heq2 : r % 3 = s % 3 := congrArg (fun x => x.2.1) heq
      have heq3 : r % 5 = s % 5 := congrArg (fun x => x.2.2.1) heq
      have heq4 : r % 7 = s % 7 := congrArg (fun x => x.2.2.2) heq
      exact eq_of_mod2357_eq (Finset.mem_range.mp hr210) (Finset.mem_range.mp hs210) heq1 heq2 heq3 heq4
    · rintro ⟨a, b, c, d⟩ hmem
      simp only [S₂, S₃, S₅, S₇, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hmem
      rcases hmem with ⟨⟨ha, hPa⟩, ⟨hb, hPb⟩, ⟨hc, hPc⟩, ⟨hd, hPd⟩⟩
      refine ⟨crt210 a b c d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩, ?_⟩
      · rw [hiff, crt210_mod2 a b c d ha, crt210_mod3 a b c d hb,
          crt210_mod5 a b c d hc, crt210_mod7 a b c d hd]
        exact ⟨hPa, hPb, hPc, hPd⟩
      · rw [crt210_mod2 a b c d ha, crt210_mod3 a b c d hb,
          crt210_mod5 a b c d hc, crt210_mod7 a b c d hd]
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product]
  ring

/-- **`P₄# = 210` Mod-210 Coprime (`48`) & Twin-Admissible (`15`) Residue Partitions + Batch 14 Fréchet:**
    1. `primorialProd 4 = 210` (`primorialProd_four_eq_210`), exact CRT count of units mod `210` is `48`,
       and exact CRT count of twin-admissible residues mod `210` is `15` (pure CRT);
    2. Instantiates Batch 14's `physical_quotient_frechet_partition_and_refinement` at `cellW = primorialProd 4`,
       paired with `frechet_floor_refinement_monotone` and `guarded_two_prime_kill_distribution`. -/
theorem twin_mod210_frechet_cell_partition_and_admissible_counts
    {T : Finset ℕ} {z c B_max Q : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hTL : ∀ x ∈ T, 2 ≤ x ∧ x ≤ B_max ∧ isGuardedRough z x)
    (hTU : ∀ x ∈ T, 2 ≤ x + 2 ∧ x + 2 ≤ B_max ∧ isGuardedRough z (x + 2)) :
    primorialProd 4 = 210 ∧
    ((Finset.range 210).filter (fun r => Nat.Coprime r 210)).card = 48 ∧
    ((Finset.range 210).filter (fun r => Nat.Coprime r 210 ∧ Nat.Coprime (r + 2) 210)).card = 15 ∧
    (let cellW := primorialProd 4
     let P_fr : Finset ℕ := T.image (fun x => x / cellW)
     let H_cls : ℕ → Finset ℕ := fun k => T.filter (fun x => x / cellW = k)
     let L_fr : ℕ := ∑ k ∈ P_fr,
       (((H_cls k).filter (fun x => ¬ x.Prime)).card +
         ((H_cls k).filter (fun x => ¬ (x + 2).Prime)).card - (H_cls k).card)
     (∀ k ∈ P_fr, H_cls k ⊆ T) ∧
     (∀ k₁ ∈ P_fr, ∀ k₂ ∈ P_fr, k₁ ≠ k₂ → Disjoint (H_cls k₁) (H_cls k₂)) ∧
     L_fr ≤ (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card) ∧
    (∀ A₁ A₂ B₁ B₂ H₁ H₂ : ℕ,
      (A₁ + A₂) + (B₁ + B₂) - (H₁ + H₂) ≤ (A₁ + B₁ - H₁) + (A₂ + B₂ - H₂)) ∧
    (∀ {q₁ q₂ N : ℕ}, 1 ≤ N → 2 * N ≤ q₁ → 2 * N ≤ q₂ →
      (q₁ - 2 * N) * (q₂ - 2 * N) + (2 * N * (q₁ + q₂ - 4 * N) + 4 * N) + 4 * N * (N - 1) = q₁ * q₂) := by
  have h48 : ((Finset.range 210).filter (fun r => Nat.Coprime r 210)).card = 48 := by
    have h := crt210_card_eq (P₂ := fun x => x % 2 ≠ 0) (P₃ := fun x => x % 3 ≠ 0)
      (P₅ := fun x => x % 5 ≠ 0) (P₇ := fun x => x % 7 ≠ 0)
      (P := fun r => Nat.Coprime r 210) (fun r => by
        rw [coprime210_iff]
        simp only [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2),
          Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 3),
          Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 5),
          Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 7)])
    have c2 : ((Finset.range 2).filter (fun x => x % 2 ≠ 0)).card = 1 := by
      rw [show (Finset.range 2).filter (fun x => x % 2 ≠ 0) = {1} by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hm⟩; match x with | 0 => norm_num at hm | 1 => rfl | _ + 2 => exact False.elim (by linarith)
        · rintro rfl; norm_num]
      simp
    have c3 : ((Finset.range 3).filter (fun x => x % 3 ≠ 0)).card = 2 := by
      rw [show (Finset.range 3).filter (fun x => x % 3 ≠ 0) = {1, 2} by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hm⟩; match x with | 0 => norm_num at hm | 1 => left; rfl | 2 => right; rfl | _ + 3 => exact False.elim (by linarith)
        · rintro (rfl | rfl) <;> norm_num]
      rw [Finset.card_pair (by norm_num)]
    have c5 : ((Finset.range 5).filter (fun x => x % 5 ≠ 0)).card = 4 := by
      rw [show (Finset.range 5).filter (fun x => x % 5 ≠ 0) = {1, 2, 3, 4} by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hm⟩
          match x with
          | 0 => norm_num at hm | 1 => left; rfl | 2 => right; left; rfl
          | 3 => right; right; left; rfl | 4 => right; right; right; rfl | _ + 5 => exact False.elim (by linarith)
        · rintro (rfl | rfl | rfl | rfl) <;> norm_num]
      simp
    have c7 : ((Finset.range 7).filter (fun x => x % 7 ≠ 0)).card = 6 := by
      rw [show (Finset.range 7).filter (fun x => x % 7 ≠ 0) = {1, 2, 3, 4, 5, 6} by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hm⟩
          match x with
          | 0 => norm_num at hm | 1 => left; rfl | 2 => right; left; rfl
          | 3 => right; right; left; rfl | 4 => right; right; right; left; rfl
          | 5 => right; right; right; right; left; rfl
          | 6 => right; right; right; right; right; rfl | _ + 7 => exact False.elim (by linarith)
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num]
      simp
    rw [h, c2, c3, c5, c7]
  have h15 : ((Finset.range 210).filter (fun r => Nat.Coprime r 210 ∧ Nat.Coprime (r + 2) 210)).card = 15 := by
    have h := crt210_card_eq
      (P₂ := fun x => x % 2 ≠ 0 ∧ (x + 2) % 2 ≠ 0)
      (P₃ := fun x => x % 3 ≠ 0 ∧ (x + 2) % 3 ≠ 0)
      (P₅ := fun x => x % 5 ≠ 0 ∧ (x + 2) % 5 ≠ 0)
      (P₇ := fun x => x % 7 ≠ 0 ∧ (x + 2) % 7 ≠ 0)
      (P := fun r => Nat.Coprime r 210 ∧ Nat.Coprime (r + 2) 210)
      (fun r => by
        rw [coprime210_iff, coprime210_iff]
        have hm2 : (r + 2) % 2 = (r % 2 + 2) % 2 := by rw [Nat.add_mod]; norm_num
        have hm3 : (r + 2) % 3 = (r % 3 + 2) % 3 := by rw [Nat.add_mod]
        have hm5 : (r + 2) % 5 = (r % 5 + 2) % 5 := by rw [Nat.add_mod]
        have hm7 : (r + 2) % 7 = (r % 7 + 2) % 7 := by rw [Nat.add_mod]
        simp only [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2),
          Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 3),
          Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 5),
          Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 7), ← hm2, ← hm3, ← hm5, ← hm7]
        tauto)
    have c2 : ((Finset.range 2).filter (fun x => x % 2 ≠ 0 ∧ (x + 2) % 2 ≠ 0)).card = 1 := by
      rw [show (Finset.range 2).filter (fun x => x % 2 ≠ 0 ∧ (x + 2) % 2 ≠ 0) = {1} by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hm, _⟩; match x with | 0 => norm_num at hm | 1 => rfl | _ + 2 => exact False.elim (by linarith)
        · rintro rfl; norm_num]
      simp
    have c3 : ((Finset.range 3).filter (fun x => x % 3 ≠ 0 ∧ (x + 2) % 3 ≠ 0)).card = 1 := by
      rw [show (Finset.range 3).filter (fun x => x % 3 ≠ 0 ∧ (x + 2) % 3 ≠ 0) = {2} by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hm1, hm2⟩
          match x with | 0 => norm_num at hm1 | 1 => norm_num at hm2 | 2 => rfl | _ + 3 => exact False.elim (by linarith)
        · rintro rfl; norm_num]
      simp
    have c5 : ((Finset.range 5).filter (fun x => x % 5 ≠ 0 ∧ (x + 2) % 5 ≠ 0)).card = 3 := by
      rw [show (Finset.range 5).filter (fun x => x % 5 ≠ 0 ∧ (x + 2) % 5 ≠ 0) = {1, 2, 4} by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hm1, hm2⟩
          match x with
          | 0 => norm_num at hm1 | 1 => left; rfl | 2 => right; left; rfl
          | 3 => norm_num at hm2 | 4 => right; right; rfl | _ + 5 => exact False.elim (by linarith)
        · rintro (rfl | rfl | rfl) <;> norm_num]
      simp
    have c7 : ((Finset.range 7).filter (fun x => x % 7 ≠ 0 ∧ (x + 2) % 7 ≠ 0)).card = 5 := by
      rw [show (Finset.range 7).filter (fun x => x % 7 ≠ 0 ∧ (x + 2) % 7 ≠ 0) = {1, 2, 3, 4, 6} by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hm1, hm2⟩
          match x with
          | 0 => norm_num at hm1 | 1 => left; rfl | 2 => right; left; rfl
          | 3 => right; right; left; rfl | 4 => right; right; right; left; rfl
          | 5 => norm_num at hm2 | 6 => right; right; right; right; rfl | _ + 7 => exact False.elim (by linarith)
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num]
      simp
    rw [h, c2, c3, c5, c7]
  exact ⟨primorialProd_four_eq_210, h48, h15,
    physical_quotient_frechet_partition_and_refinement (Q := Q) hz_le hc_le hz4 hTL hTU,
    frechet_floor_refinement_monotone,
    fun hN hq1 hq2 => (guarded_two_prime_kill_distribution hN hq1 hq2).1⟩

-- ============================================================================
-- Section 4: Gate 4 (`R13a→R13b`) Origin-Pinned & Exponential Chernoff Welds
-- ============================================================================

/-- **Gate 4 (`R13a→R13b`) Origin-Pinned Korial-3 & Exponential Chernoff Weld:**
    Pairs `gate3b_gate4_korial3_origin_pinned_twin_survival_bridge` (`R13.6`, including the
    Inert-Champion pure-`InertSmall` reduction on `[q^2, hi]`) directly with
    `gate4_character_ftdm_exponential_chernoff_origin_weld` (`R13a→R13b` coupled channel count
    `4 * |S_live| = (D - 3) * Tw_sel` and frame-locked Chernoff zero-desert exponential ceiling). -/
theorem korialK_primorial_mod210_to_gate4_origin_weld
    (S_mm : Finset ℕ) {χD : ℕ → ℤ} {q hi gap L_mm : ℕ} (hχD : IsDiscreteQuadChar χD)
    (hq2 : 2 ≤ q) (hhi : hi + gap < q ^ 3) (hLmm : L_mm ≤ S_mm.card)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χD n = -1 ∧ χD (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + gap)))
    {D step b₁ b₂ L m : ℕ} {χP : ℕ → ℤ} (Q_sel Q₂ : Finset ℕ)
    (hχP : IsPrimeQuadChar D χP) (hD7 : 7 ≤ D) (hD34 : χP (D - 1) = -1)
    (hb : b₁ ≤ b₂) (hcop_sD : Nat.Coprime step D) (hgap_D : ¬ (D ∣ (b₂ - b₁)))
    (hdisj : Disjoint Q_sel Q₂) (hD_sel : D ∉ Q_sel) (hD_Q₂ : D ∉ Q₂)
    (hQsel : ∀ r ∈ Q_sel, Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)))
    (hQ₂ : ∀ r ∈ Q₂, Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)) ∧
      ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) r d = 4) :
    let P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χD p = 1)
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χD r = -1)
    let S_lo_comp := S_mm.filter (fun n => ¬ Nat.Prime n)
    let S_hi_comp := S_mm.filter (fun n => ¬ Nat.Prime (n + gap))
    let S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))
    let T_m_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ n)).card
    let T_p_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ (n + gap))).card
    let InertSmall_lo := ∑ r ∈ P_inert_sq, (S_lo_comp.filter (fun n => n.minFac = r)).card
    let InertSmall_hi := ∑ r ∈ P_inert_sq, (S_hi_comp.filter (fun n => (n + gap).minFac = r)).card
    let P₁ := D * ∏ q ∈ Q_sel, q
    let P₂ := ∏ q ∈ Q₂, q
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let S_live := charFTDMLiveChannels D χP Q_sel step b₁ b₂
    let f₁ : ℕ → ℕ := fun r =>
      (if χP (step * r + b₁) = -1 ∧ χP (step * r + b₂) = -1 then 1 else 0) *
        harmonicBothOpenInd Q_sel step b₁ b₂ r
    let S_zero := (Finset.range (P₁ * P₂)).filter (fun a =>
      slidingWindowCount (P₁ * P₂) L (fun j => f₁ j * harmonicBothOpenInd Q₂ step b₁ b₂ j) a = 0)
    ((T_m_split + T_p_split < L_mm + S_bothComp.card →
        ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap)) ∧
      ((∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + gap) → Nat.Prime p → χD p ≠ 1) →
        T_m_split = InertSmall_lo ∧
        T_p_split = InertSmall_hi ∧
        (InertSmall_lo + InertSmall_hi < L_mm + S_bothComp.card →
          ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap)))) ∧
    (4 * (S_live.card : ℤ) = ((D : ℤ) - 3) * ((∏ q ∈ Q_sel, (q - 2) : ℕ) : ℤ) ∧
      (L = m * P₁ → P₂ ^ (m * S_live.card) * S_zero.card ≤ P₁ * P₂ * (P₂ - Tw₂) ^ (m * S_live.card))) := by
  have h13_6 := gate3b_gate4_korial3_origin_pinned_twin_survival_bridge S_mm hχD hq2 hhi hLmm hS
  have h13_c := gate4_character_ftdm_exponential_chernoff_origin_weld (m := m) Q_sel Q₂ hχP hD7 hD34
    hb hcop_sD hgap_D hdisj hD_sel hD_Q₂ hQsel hQ₂
  exact ⟨h13_6, ⟨h13_c.1, h13_c.2.2.2⟩⟩


end ExactFlickerTheorem.TwinPrimes.Research.KorialKPrimorialFrechetAndGate4Bridge
