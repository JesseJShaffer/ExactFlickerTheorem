import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
import Goldbach.Research.PairedContinuation.Mod12SquareGroupExtremisCert
import Goldbach.Research.PairedContinuation.ResetCircleG3Convolution
import Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
import Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
import Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
import ExactSpecies.ExactSpecies_canonicalDefinitions
import FlickerWaveform.ExactFlicker

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachOMCCatalanSmoothFlickerPincerBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (RationalPincer)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.Topologies.ModularSignatures
  (chi4Nat)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx
  (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions
  (catalanWeightQ catalanPowerSeriesTrunc markedCatalanPowerSeriesTrunc)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
  (gpfMaxPrime)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (nativePrimeAt)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair classifyEvenMod12 mod12_E4_E10_exact_eight_of_eight_square_extinction)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcLowerPrimes omcUpperPrimes omcWitnessPA omcMissSet omcCCSet lpfOwnerSlice
   omc_six_cardinality_conservation disjoint_lpf_owner_partition chi4Sign omcChiralSignedCount
   omc_chiral_mod4_split FactorialCosetSteppingSurvivalGate
   binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
   binary_goldbach_of_factorial_coset_stepping_above_fact6_sq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareGroupExtremisCert
  (isLadderSquareImmune progressive_MN_bilateral_square_extinction)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ResetCircleG3Convolution
  (GateA4_G3NonVanishing GateA4_ZeroMomentExceeds320 gateA4_of_zeroMomentExceeds320
   binary_goldbach_of_gateA4_above_fact7_sq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
  (catalan_raster_species_projection_and_abel)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
  (korialPrimeProd korial_rough_first_Pk_and_omega_bound)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
  (pincerLoQ pincerHiQ memPincerQ)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.51` (Option 4) — Pure-Discrete Goldbach OMC × Chiral Catalan × Smooth Model-B × `#150` Pincer Upgrade

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):

1. **Uncollapsed OMC 6-Cardinality Conservation × LPF/GPF × 14 Exact Species × Primorial `P-k` (`omc_six_card_lpf_gpf_species_and_primorial_partition`):**
   Retains both `A.5` OMC conservation laws strictly uncollapsed alongside zero-overlap `Nat.minFac` (LPF),
   `gpfMaxPrime` (GPF), all `14` `ExactSpecies14` strata on upper complements `E - a`, and `G2.49` K-orial
   distinct-contributor bounds `ω(E - a) ≤ K`.
2. **Mirrored Smooth Model-B `r = -1` Cancellation & `E04/E10` / `M_N = 4 W_N` Square Immunity (`omcModelBRankWeight`, `omc_mirrored_modelB_neg_one_and_square_immunity`):**
   Annihilates 100% of powered `x²`-absorber upper complements (`B + ℓ > 0`) identically via Model-B `r = -1`
   while preserving `E04/E10` `8/8` wheel immunity and `A.8` progressive `M_N = 4 W_N` bilateral square extinction.
3. **Chiral `χ₄` Catalan Product × Exact Telescoping `#150` Abel Pincer (`omc_catalan_chiral_abel_rationalPincer_bracket`):**
   Combines `omc_chiral_mod4_split` (`W1 + W3 = W(E)` without canceling `χ₄`), Batch 14's exact
   `catalanWeightQ(a) * catalanWeightQ(E - a) = catalanWeightQ(a * (E - a))`, and exact `invSq`
   telescoping to enclose `∑ w(n) catalanWeightQ(n)` directly inside any `#150` `RationalPincer I` bounding
   partial sums `A(j)`.
4. **Route-Separated `J1` & `Gate A4` Transfers (`omc_smooth_catalan_j1_and_gateA4_transfer`):**
   Feeds strictly separated coset-anchored capstones at `(7!)² = 25,401,600` & `(6!)² = 518,400`.
-/

-- ============================================================================
-- Section 1: Exact 14-Species Carrier & OMC Multi-Slice Partition
-- ============================================================================

/-- Finite Finset enumerating all 14 canonical `ExactSpecies14` constructors (`#028`). -/
def allFourteenSpeciesFinset : Finset ExactSpecies14 :=
  {.UNIT, .P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ,
   .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C}

theorem mem_allFourteenSpeciesFinset (sp : ExactSpecies14) : sp ∈ allFourteenSpeciesFinset := by
  cases sp <;> simp [allFourteenSpeciesFinset]

private lemma gpfMaxPrime_spec_gb {n : ℕ} (hn2 : 2 ≤ n) :
    Nat.Prime (gpfMaxPrime n) ∧ gpfMaxPrime n ∣ n ∧
    ∀ q : ℕ, Nat.Prime q → q ∣ n → q ≤ gpfMaxPrime n := by
  have hp_dvd := Nat.minFac_dvd n
  have hp_pr : Nat.Prime n.minFac := Nat.minFac_prime (by lia)
  have hmem : n.minFac ∈ primeSupportFinset n := by
    unfold primeSupportFinset
    exact (mem_primeDivisorSupport_iff (by lia)).mpr ⟨hp_pr, hp_dvd⟩
  have hne : (primeSupportFinset n).Nonempty := ⟨n.minFac, hmem⟩
  have hgpf : gpfMaxPrime n = (primeSupportFinset n).max' hne := by
    unfold gpfMaxPrime
    simp only [hne, ↓reduceDIte]
  rw [hgpf]
  have hspec := (mem_primeDivisorSupport_iff (by lia)).mp ((primeSupportFinset n).max'_mem hne)
  exact ⟨hspec.1, hspec.2, fun q hq hqn => (primeSupportFinset n).le_max' q (by
    unfold primeSupportFinset
    exact (mem_primeDivisorSupport_iff (by lia)).mpr ⟨hq, hqn⟩)⟩

/-- **Uncollapsed OMC 6-Cardinality Conservation × LPF/GPF × 14 Exact Species × Primorial `P-k`:**
    1. Both `A.5` 6-cardinality conservation laws remain uncollapsed;
    2. Disjoint LPF slices `H_q^{LPF}(𝒫_low)` sum to `|A_miss|` (`#067`);
    3. Disjoint GPF slices `gpfMaxPrime (E - a)` and `ExactSpecies14` strata partition `A_miss` cleanly;
    4. Whenever `E ≤ korialPrimeProd m (K + 1)`, every `m`-rough upper complement `E - a` (`a ∈ A_miss`,
       `1 ≤ a`) obeys the Primorial/K-orial distinct-contributor cap `(E - a).primeFactors.card ≤ K`. -/
theorem omc_six_card_lpf_gpf_species_and_primorial_partition
    (E m K : ℕ) (W_win : Finset ℕ)
    (hwin : ∀ a ∈ W_win, 1 ≤ a ∧ a + 2 ≤ E)
    (hm_bound : E ≤ korialPrimeProd m (K + 1)) :
    let Q := (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime
    ((omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card) ∧
    ((omcWitnessPA E W_win).card + W_win.card =
      (omcLowerPrimes W_win).card + (omcUpperPrimes E W_win).card + (omcCCSet E W_win).card) ∧
    ((Q : Set ℕ).PairwiseDisjoint (lpfOwnerSlice E W_win) ∧
      (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) = (omcMissSet E W_win).card) ∧
    ((omcMissSet E W_win).card =
      ∑ q ∈ Finset.Icc 2 E, ((omcMissSet E W_win).filter (fun a => gpfMaxPrime (E - a) = q)).card) ∧
    ((omcMissSet E W_win).card =
      ∑ sp ∈ allFourteenSpeciesFinset,
        ((omcMissSet E W_win).filter (fun a => exactSpeciesOf (E - a) = sp)).card) ∧
    (∀ a ∈ omcMissSet E W_win,
      (∀ p ∈ (E - a).primeFactors, nativePrimeAt m ≤ p) → (E - a).primeFactors.card ≤ K) := by
  have hcons := omc_six_cardinality_conservation E W_win
  have hwin2 : ∀ a ∈ W_win, a + 2 ≤ E := fun a ha => (hwin a ha).2
  have hlpf := disjoint_lpf_owner_partition (E := E) (W_win := W_win) hwin2
  have hgpf : (omcMissSet E W_win).card =
      ∑ q ∈ Finset.Icc 2 E, ((omcMissSet E W_win).filter (fun a => gpfMaxPrime (E - a) = q)).card := by
    have hmaps : ∀ a ∈ omcMissSet E W_win, gpfMaxPrime (E - a) ∈ Finset.Icc 2 E := fun a ha => by
      have ha_w := (Finset.mem_filter.mp ha).1
      have ha_le := hwin2 a ha_w
      have h2 : 2 ≤ E - a := by lia
      obtain ⟨hg_pr, hg_dvd, _⟩ := gpfMaxPrime_spec_gb h2
      exact Finset.mem_Icc.mpr ⟨hg_pr.two_le, le_trans (Nat.le_of_dvd (by lia) hg_dvd) (Nat.sub_le E a)⟩
    exact Finset.card_eq_sum_card_fiberwise (f := fun a => gpfMaxPrime (E - a))
      (s := omcMissSet E W_win) (t := Finset.Icc 2 E) hmaps
  have hsp : (omcMissSet E W_win).card =
      ∑ sp ∈ allFourteenSpeciesFinset,
        ((omcMissSet E W_win).filter (fun a => exactSpeciesOf (E - a) = sp)).card := by
    have hmaps : ∀ a ∈ omcMissSet E W_win, exactSpeciesOf (E - a) ∈ allFourteenSpeciesFinset :=
      fun a _ => mem_allFourteenSpeciesFinset _
    exact Finset.card_eq_sum_card_fiberwise (f := fun a => exactSpeciesOf (E - a))
      (s := omcMissSet E W_win) (t := allFourteenSpeciesFinset) hmaps
  have hpk : ∀ a ∈ omcMissSet E W_win,
      (∀ p ∈ (E - a).primeFactors, nativePrimeAt m ≤ p) → (E - a).primeFactors.card ≤ K := by
    intro a ha hr
    have ha_w := (Finset.mem_filter.mp ha).1
    obtain ⟨ha1, ha2⟩ := hwin a ha_w
    have hpos : 1 ≤ E - a := by lia
    have hlt : E - a < korialPrimeProd m (K + 1) := by lia
    exact ((korial_rough_first_Pk_and_omega_bound m K).2.2.2 (E - a) hpos hr).2 hlt
  exact ⟨hcons.1, hcons.2, ⟨hlpf.1, hlpf.2.1⟩, hgpf, hsp, hpk⟩

-- ============================================================================
-- Section 2: Mirrored Smooth Model-B `r = -1` Cancellation & Square Immunity
-- ============================================================================

/-- Pure-`ℚ` mirrored OMC Model-B rank weight on upper reflection `E - a`:
    `(r ^ (if (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0 then 0 else 1)) * w a`. -/
def omcModelBRankWeight (r : ℚ) (w : ℕ → ℚ) (E a : ℕ) : ℚ :=
  (r ^ (if (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0 then 0 else 1)) * w a

/-- **Mirrored OMC Smooth Model-B `r = -1` Cancellation + `E04/E10` & `A.8` Square Immunity:**
    1. Summing `omcModelBRankWeight (-1)` and untwisted `w` over `W_win` annihilates 100% of
       powered `x²`-absorber upper complements (`B + ℓ > 0`) identically, leaving `2 ×` the
       squarefree-upper subset (`B + ℓ = 0`);
    2. Bundles `E04/E10` `8/8` mod-30 wheel square extinction (`mod12_E4_E10_exact_eight_of_eight_square_extinction`)
       and `A.8` progressive `M_N = 4 W_N` bilateral square extinction (`progressive_MN_bilateral_square_extinction`). -/
theorem omc_mirrored_modelB_neg_one_and_square_immunity
    (E : ℕ) (W_win : Finset ℕ) (w : ℕ → ℚ) :
    ((∑ a ∈ W_win, omcModelBRankWeight (-1) w E a) + ∑ a ∈ W_win, w a =
      2 * ∑ a ∈ W_win.filter (fun a => (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0), w a) ∧
    (2 ∣ E → (classifyEvenMod12 E = .E04 ∨ classifyEvenMod12 E = .E10) →
      E % 6 = 4 ∧ ∀ a T : ℕ, a ≤ E → a % 2 = 1 → a % 3 ≠ 0 → (E - a) % 3 ≠ 0 →
        a ≠ T * T ∧ E - a ≠ T * T) ∧
    (∀ N a T₁ T₂ : ℕ, isLadderSquareImmune N a → isLadderSquareImmune N (E - a) →
      a ≠ T₁ * T₁ ∧ E - a ≠ T₂ * T₂) := by
  have hmodelB : (∑ a ∈ W_win, omcModelBRankWeight (-1) w E a) + ∑ a ∈ W_win, w a =
      2 * ∑ a ∈ W_win.filter (fun a => (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0), w a := by
    unfold omcModelBRankWeight
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hBl : (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0
    · simp [hBl]; ring
    · simp only [hBl, ↓reduceIte, pow_one]; ring
  have he4 : 2 ∣ E → (classifyEvenMod12 E = .E04 ∨ classifyEvenMod12 E = .E10) →
      E % 6 = 4 ∧ ∀ a T : ℕ, a ≤ E → a % 2 = 1 → a % 3 ≠ 0 → (E - a) % 3 ≠ 0 →
        a ≠ T * T ∧ E - a ≠ T * T := fun hEv hR => by
    have hm := mod12_E4_E10_exact_eight_of_eight_square_extinction hEv hR
    exact ⟨hm.1, hm.2.2.2.2⟩
  exact ⟨hmodelB, he4, fun _ _ _ _ hL hU => progressive_MN_bilateral_square_extinction hL hU⟩

-- ============================================================================
-- Section 3: Chiral Catalan Product × Telescoping `#150` Abel Pincer × Routes
-- ============================================================================

private lemma invSq_telescope_eq_one (N : ℕ) (hN : 1 ≤ N) :
    let invSq : ℕ → ℚ := fun n => if n = 0 then 0 else ((n : ℚ) ^ 2)⁻¹
    invSq N + ∑ n ∈ Finset.Icc 1 (N - 1), (invSq n - invSq (n + 1)) = 1 := by
  intro invSq
  induction N with
  | zero => lia
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · have h0 : Finset.Icc 1 (1 - 1) = ∅ := by simp
      simp [invSq]
    · have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp; lia
      have hsub : k + 1 - 1 = k := rfl
      rw [hsub, hIcc, Finset.sum_insert hnot]
      have hih := ih hk_pos
      linarith

/-- **Chiral `χ₄` Catalan Product × Exact Telescoping `#150` Abel `RationalPincer` Bracket:**
    1. Preserves `omc_chiral_mod4_split` (`W1 + W3 = W(E)` without canceling `χ₄`), and reflected
       Catalan weight `catalanWeightQ a * catalanWeightQ (E - a) = catalanWeightQ (a * (E - a))`;
    2. Whenever all finite-carrier signed partial sums `A j = ∑_{n=1}^j w(n) χ₄(n)` lie inside a
       `#150` `RationalPincer I` (`1 ≤ j ≤ N`), the full weighted Catalan sum `∑_{n=1}^N w(n) catalanWeightQ(n)`
       is trapped losslessly inside the EXACT SAME `#150` pincer `I` via telescoping of `invSq n - invSq (n + 1)`! -/
theorem omc_catalan_chiral_abel_rationalPincer_bracket
    (E N a : ℕ) (W_win : Finset ℕ) (hodd : ∀ x ∈ W_win, x % 2 = 1) (_haE : a ≤ E)
    (hN : 1 ≤ N) (w : ℕ → ℚ) (I : RationalPincer)
    (hA_mem : ∀ j ∈ Finset.Icc 1 N,
      memPincerQ (∑ n ∈ Finset.Icc 1 j, w n * (chi4Nat n : ℚ)) I) :
    let W1 := (omcWitnessPA E W_win).filter (fun x => x % 4 = 1)
    let W3 := (omcWitnessPA E W_win).filter (fun x => x % 4 = 3)
    (W1.card + W3.card = (omcWitnessPA E W_win).card ∧
      omcChiralSignedCount E W_win = (W1.card : ℤ) - (W3.card : ℤ)) ∧
    (catalanWeightQ a * catalanWeightQ (E - a) = catalanWeightQ (a * (E - a))) ∧
    ((markedCatalanPowerSeriesTrunc N).map (MvPolynomial.eval (fun _ => (1 : ℚ))) =
      catalanPowerSeriesTrunc N) ∧
    memPincerQ (∑ n ∈ Finset.Icc 1 N, w n * catalanWeightQ n) I := by
  have hchiral := omc_chiral_mod4_split (E := E) hodd
  refine ⟨hchiral, ?_, ?_, ?_⟩
  · exact (ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ_mul a (E - a)).symm
  · exact ExactSpecies.Catalan.CatalanWeightingFunctions.markedCatalanPowerSeries_eval_all_ones_eq_catalanPowerSeries N
  · have hAbel : ∑ n ∈ Finset.Icc 1 N, w n * catalanWeightQ n =
        (∑ k ∈ Finset.Icc 1 N, w k * (chi4Nat k : ℚ)) * (if N = 0 then 0 else ((N : ℚ) ^ 2)⁻¹) +
        ∑ n ∈ Finset.Icc 1 (N - 1),
          (∑ k ∈ Finset.Icc 1 n, w k * (chi4Nat k : ℚ)) *
            ((if n = 0 then 0 else ((n : ℚ) ^ 2)⁻¹) - (if n + 1 = 0 then 0 else (((n + 1 : ℕ) : ℚ) ^ 2)⁻¹)) := by
      have hcat1 := catalan_raster_species_projection_and_abel N 1 1 1 (by lia) (by lia) (by norm_num) w
      exact hcat1.2.2.2
    let invSq : ℕ → ℚ := fun n => if n = 0 then 0 else ((n : ℚ) ^ 2)⁻¹
    let A : ℕ → ℚ := fun j => ∑ k ∈ Finset.Icc 1 j, w k * (chi4Nat k : ℚ)
    have hinvN_nn : 0 ≤ invSq N := by
      dsimp only [invSq]; split_ifs <;> positivity
    have hdiff_nn : ∀ n ∈ Finset.Icc 1 (N - 1), 0 ≤ invSq n - invSq (n + 1) := fun n hn => by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn0 : n ≠ 0 := by lia
      have hn10 : n + 1 ≠ 0 := Nat.succ_ne_zero n
      dsimp only [invSq]
      simp only [hn0, hn10, ↓reduceIte]
      have hsq_le : ((n : ℚ) ^ 2) ≤ (((n + 1 : ℕ) : ℚ) ^ 2) := by
        have : (n : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ n
        have hn0Q : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
        nlinarith
      have hsq_pos : (0 : ℚ) < ((n : ℚ) ^ 2) := by
        have : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn1
        positivity
      have hinv_le : (((n + 1 : ℕ) : ℚ) ^ 2)⁻¹ ≤ ((n : ℚ) ^ 2)⁻¹ :=
        inv_anti₀ hsq_pos hsq_le
      linarith
    have htel := invSq_telescope_eq_one N hN
    change invSq N + ∑ n ∈ Finset.Icc 1 (N - 1), (invSq n - invSq (n + 1)) = 1 at htel
    have hLo : pincerLoQ I ≤ ∑ n ∈ Finset.Icc 1 N, w n * catalanWeightQ n := by
      rw [hAbel]
      change pincerLoQ I ≤ A N * invSq N + ∑ n ∈ Finset.Icc 1 (N - 1), A n * (invSq n - invSq (n + 1))
      have htop : pincerLoQ I * invSq N ≤ A N * invSq N :=
        mul_le_mul_of_nonneg_right (hA_mem N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).1 hinvN_nn
      have hsum : ∑ n ∈ Finset.Icc 1 (N - 1), pincerLoQ I * (invSq n - invSq (n + 1)) ≤
          ∑ n ∈ Finset.Icc 1 (N - 1), A n * (invSq n - invSq (n + 1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnN : n ≤ N := le_trans (Finset.mem_Icc.mp hn).2 (Nat.sub_le N 1)
        exact mul_le_mul_of_nonneg_right
          (hA_mem n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hnN⟩)).1 (hdiff_nn n hn)
      rw [← Finset.mul_sum] at hsum
      have hcomb := add_le_add htop hsum
      rw [← mul_add, htel, mul_one] at hcomb
      exact hcomb
    have hHi : ∑ n ∈ Finset.Icc 1 N, w n * catalanWeightQ n ≤ pincerHiQ I := by
      rw [hAbel]
      change A N * invSq N + ∑ n ∈ Finset.Icc 1 (N - 1), A n * (invSq n - invSq (n + 1)) ≤ pincerHiQ I
      have htop : A N * invSq N ≤ pincerHiQ I * invSq N :=
        mul_le_mul_of_nonneg_right (hA_mem N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).2 hinvN_nn
      have hsum : ∑ n ∈ Finset.Icc 1 (N - 1), A n * (invSq n - invSq (n + 1)) ≤
          ∑ n ∈ Finset.Icc 1 (N - 1), pincerHiQ I * (invSq n - invSq (n + 1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnN : n ≤ N := le_trans (Finset.mem_Icc.mp hn).2 (Nat.sub_le N 1)
        exact mul_le_mul_of_nonneg_right
          (hA_mem n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hnN⟩)).2 (hdiff_nn n hn)
      rw [← Finset.mul_sum] at hsum
      have hcomb := add_le_add htop hsum
      rw [← mul_add, htel, mul_one] at hcomb
      exact hcomb
    exact ⟨hLo, hHi⟩

/-- **Route-Separated Binary Goldbach Transfers (`J1` Factorial Coset OMC vs. `Gate A4` Zero Moment):**
    Keeps Jesse's `J1` route (`FactorialCosetSteppingSurvivalGate 7 / 6`) strictly separated from
    Antigravity's `Gate A4` (`GateA4_G3NonVanishing 2540160` / `GateA4_ZeroMomentExceeds320 2540160`). -/
theorem omc_smooth_catalan_j1_and_gateA4_transfer :
    (FactorialCosetSteppingSurvivalGate 7 → ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E) ∧
    (FactorialCosetSteppingSurvivalGate 6 → ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E) ∧
    (GateA4_G3NonVanishing 2540160 → ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E) ∧
    (GateA4_ZeroMomentExceeds320 2540160 → ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E) :=
  ⟨binary_goldbach_of_factorial_coset_stepping_above_fact7_sq,
   binary_goldbach_of_factorial_coset_stepping_above_fact6_sq,
   binary_goldbach_of_gateA4_above_fact7_sq,
   fun hZ => binary_goldbach_of_gateA4_above_fact7_sq (gateA4_of_zeroMomentExceeds320 (by norm_num) hZ)⟩

#print axioms mem_allFourteenSpeciesFinset
#print axioms omc_six_card_lpf_gpf_species_and_primorial_partition
#print axioms omc_mirrored_modelB_neg_one_and_square_immunity
#print axioms omc_catalan_chiral_abel_rationalPincer_bracket
#print axioms omc_smooth_catalan_j1_and_gateA4_transfer

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachOMCCatalanSmoothFlickerPincerBridge
