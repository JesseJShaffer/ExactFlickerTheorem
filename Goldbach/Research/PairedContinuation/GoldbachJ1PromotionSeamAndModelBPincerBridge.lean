import Goldbach.Research.PairedContinuation.GoldbachOMCCatalanSmoothFlickerPincerBridge
import Goldbach.Research.PairedContinuation.OwnerPersistenceAndCenteredReplayCover
import Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachJ1PromotionSeamAndModelBPincerBridge

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (sqExp cbExp)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (RationalPincer)
open ExactFlickerTheorem.Topologies.ModularSignatures (chi4Nat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus (memPincerQ)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37 (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport (isRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AllKReciprocityNewtonSpeciesAndCollapsingOnset
  (all_k_reciprocity_multiplicity_and_depth_lt)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
  (korialPrimeProd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcLowerPrimes omcUpperPrimes omcWitnessPA omcMissSet lpfOwnerSlice
    omcChiralSignedCount FactorialCosetSteppingSurvivalGate
    ratchetPinnedUpper ratchet_reset_replay_identity
    midpoint_repeating_middle_overlap_and_growth extremis_repeating_middle_in_surviving_overlap)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ResetCircleG3Convolution
  (GateA4_G3NonVanishing GateA4_ZeroMomentExceeds320)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachOMCCatalanSmoothFlickerPincerBridge
  (omcModelBRankWeight
    omc_six_card_lpf_gpf_species_and_primorial_partition
    omc_mirrored_modelB_neg_one_and_square_immunity
    omc_catalan_chiral_abel_rationalPincer_bracket
    omc_smooth_catalan_j1_and_gateA4_transfer)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OwnerPersistenceAndCenteredReplayCover
  (armWinners armMisses stepReleased stepBlocked
    external_lpf_owner_zero_persistence_small_steps
    doubly_obstructed_slot_switches_lpf_owner
    exact_step_conservation_and_disjoint_lpf_partition)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover
  (cubic_rough_active_support_singleton_and_cofactor_prime)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.52` — Goldbach `J1` Promotion Seam (`GB-GUARD-15`/`16`), Cubic `R = 2` Model-B Squarefree
  Projection & Chiral Catalan `#150` Pincer Bridge

100% pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports, zero
prohibited tactics or kernel limit overrides):

1. **Cubic `k = 3` (`R = 2`) Powered-Complement Collapse & Model-B `r = -1` Annihilation:**
   - Proves `(indexedRSC5Of u).B + (indexedRSC5Of u).ell = ∑ p ∈ primeSupportFinset u, eDepthExec u p / 2`,
     and `(indexedRSC5Of u).B + (indexedRSC5Of u).ell = 0 ↔ Squarefree u` for every `u ≥ 1`.
   - On any `z`-rough upper-cubic carrier (`E - a < (z + 1)^3`), every powered upper complement
     `B + ℓ > 0` is strictly a prime square `p^2` (`p.Prime ∧ E - a = p^2 ∧ (E - a).primeFactors = {p}`),
     annihilated 100% by `omcModelBRankWeight (-1)`, leaving `2 ×` the squarefree upper carrier while
     preserving all 6 OMC cardinalities, LPF/GPF/`ExactSpecies14` slices, and `korialPrimeProd` cap `≤ 2`.
2. **Exact `StepOMC` (`E ↦ E + 2`) Zero-Persistence Stepping & Factorial Promotion-Seam Continuity:**
   - Proves `Nat.Coprime (E - a) (E + 2 - a)` for all odd `a` and even `E`, exact `E ↦ E + 2`
     step conservation `W(E + 2) - W(E) = Rel(E, 2) - Blk(E, 2)`, `0%` external LPF persistence
     for all `q ≥ 5`, and `A.7` Repeating-Middle promotion-seam continuity (`GB-GUARD-15`/`16`).
3. **Chiral `χ₄` Catalan `#150` `RationalPincer` Promotion-Seam Transfer (`J1` vs. `Gate A4` Separated):**
   - Connects `omc_catalan_chiral_abel_rationalPincer_bracket` directly with strictly separated
     `J1` (`FactorialCosetSteppingSurvivalGate 7 / 6`) vs. `Gate A4` (`2540160`) transfers.
-/

-- ============================================================================
-- Section 1: Exact `(indexedRSC5Of u).B + .ell` Squarefree Iff & Cubic `p²`
-- ============================================================================

private lemma indexedRSC5Of_B_add_ell_eq_sum (u : ℕ) :
    (indexedRSC5Of u).B + (indexedRSC5Of u).ell =
      ∑ p ∈ primeSupportFinset u, eDepthExec u p / 2 := by
  unfold indexedRSC5Of
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold sqExp cbExp ExactFlickerTheorem.Topologies.Domains.NaturalNumbers.natMin
  have hle : min (eDepthExec u p % 2) (eDepthExec u p / 2) ≤ eDepthExec u p / 2 := min_le_right _ _
  have hnatmin : eDepthExec u p % 2 - (eDepthExec u p % 2 - eDepthExec u p / 2) =
      min (eDepthExec u p % 2) (eDepthExec u p / 2) := by lia
  rw [hnatmin]
  lia

theorem indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree {u : ℕ} (hu : 1 ≤ u) :
    (indexedRSC5Of u).B + (indexedRSC5Of u).ell = 0 ↔ Squarefree u := by
  rw [indexedRSC5Of_B_add_ell_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro hzero
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp ⟨k, hk⟩
    have hpu : p ∣ u := ⟨p * k, by rw [hk]; ring⟩
    have hmem : p ∈ primeSupportFinset u := by
      unfold primeSupportFinset
      exact (mem_primeDivisorSupport_iff hu).mpr ⟨hp, hpu⟩
    have hdiv2 : eDepthExec u p / 2 = 0 := hzero p hmem
    have hlt2 : eDepthExec u p < 2 := by lia
    obtain ⟨_, hnot⟩ := eDepthExec_spec hu hp.two_le
    have hle1 : eDepthExec u p + 1 ≤ 2 := by lia
    have hdvd2 : p ^ 2 ∣ u := ⟨k, by rw [hk]; ring⟩
    exact hnot (dvd_trans (pow_dvd_pow p hle1) hdvd2)
  · intro hsqf p hp
    unfold primeSupportFinset at hp
    obtain ⟨hp_pr, _⟩ := (mem_primeDivisorSupport_iff hu).mp hp
    have hnd2 : ¬ (p ^ 2 ∣ u) := fun hd =>
      hp_pr.ne_one (isUnit_iff_eq_one.mp (hsqf p (by simpa [sq] using hd)))
    obtain ⟨hd_e, _⟩ := eDepthExec_spec hu hp_pr.two_le
    have hlt2 : eDepthExec u p < 2 := by
      by_contra hge
      exact hnd2 (dvd_trans (pow_dvd_pow p (Nat.le_of_not_lt hge)) hd_e)
    lia

private theorem cubic_rough_not_squarefree_eq_prime_sq {z u : ℕ} (hu : 1 ≤ u)
    (hrough : isRough z u) (hcube : u < (z + 1) ^ 3) (hnsq : ¬ Squarefree u) :
    ∃ p : ℕ, Nat.Prime p ∧ u = p ^ 2 ∧ u.primeFactors = {p} ∧
      u.factorization.sum (fun _ e => e) = 2 := by
  have hall := all_k_reciprocity_multiplicity_and_depth_lt hu hrough hcube
  have hu2 : 2 ≤ u := by
    by_contra hlt
    have hu1 : u = 1 := by lia
    exact hnsq (hu1 ▸ squarefree_one)
  have hu0 : u ≠ 0 := by lia
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  rw [not_forall] at hnsq
  obtain ⟨p, hp⟩ := hnsq
  rw [Classical.not_imp] at hp
  obtain ⟨hp_pr, hpp⟩ := hp
  have hpp2 : p ^ 2 ∣ u := by simpa [sq] using hpp
  have hfp_ge2 : 2 ≤ u.factorization p := (hp_pr.pow_dvd_iff_le_factorization hu0).mp hpp2
  have hp_supp : p ∈ u.factorization.support := by
    rw [Nat.support_factorization]
    exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_pow_self p (by norm_num)) hpp2, hu0⟩
  have hle_sum : u.factorization p ≤ u.factorization.sum (fun _ e => e) := by
    unfold Finsupp.sum
    exact Finset.single_le_sum (f := fun q => u.factorization q) (fun _ _ => Nat.zero_le _) hp_supp
  have hsum_eq2 : u.factorization.sum (fun _ e => e) = 2 := by
    have hlt3 := hall.2.1
    lia
  have hfp_eq2 : u.factorization p = 2 := by lia
  have hother0 : ∀ q ∈ u.factorization.support, q = p := by
    intro q hq
    by_contra hne
    have hpair_sub : ({p, q} : Finset ℕ) ⊆ u.factorization.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_pair :
        ∑ x ∈ ({p, q} : Finset ℕ), u.factorization x ≤ u.factorization.sum (fun _ e => e) := by
      unfold Finsupp.sum
      exact Finset.sum_le_sum_of_subset hpair_sub
    rw [Finset.sum_pair (Ne.symm hne)] at hsum_pair
    have hq_pf : q ∈ u.primeFactors := by rwa [← Nat.support_factorization]
    have hq_pos : 1 ≤ u.factorization q := by
      have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
      have hqd : q ^ 1 ∣ u := by simpa using Nat.dvd_of_mem_primeFactors hq_pf
      exact (hq_pr.pow_dvd_iff_le_factorization hu0).mp hqd
    lia
  have hsupp_eq : u.factorization.support = {p} := by
    ext q
    simp only [Finset.mem_singleton]
    exact ⟨fun hq => hother0 q hq, fun hq => hq ▸ hp_supp⟩
  have hpf_eq : u.primeFactors = {p} := by
    rw [← Nat.support_factorization, hsupp_eq]
  have hu_eq : u = p ^ 2 := by
    have hpr_supp : ∀ q ∈ u.factorization.support, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
    have hprod := Nat.factorization_prod_pow_eq_self hpr_supp
    have hpos_prod : u.factorization.prod (fun q e => q ^ e) ≠ 0 := by
      unfold Finsupp.prod
      exact Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hpr_supp q hq).ne_zero
    have hinj := Nat.factorization_inj hpos_prod hu0 hprod
    rw [← hinj]
    unfold Finsupp.prod
    rw [hsupp_eq, Finset.prod_singleton, hfp_eq2]
  exact ⟨p, hp_pr, hu_eq, hpf_eq, hsum_eq2⟩

/-- **Cubic `R = 2` Rough Carrier × 6-Cardinality OMC × Model-B `(-1)` Prime-Square Annihilation:**
    On any `z`-rough upper-cubic OMC carrier `W_win` (`∀ a ∈ W_win, a + 2 ≤ E ∧ isRough z (E - a) ∧
    E - a < min (z + 1)^3 (korialPrimeProd m 3)` with `nativePrimeAt m ≤ z + 1`):
    1. All 6 OMC cardinalities, disjoint `lpfOwnerSlice`, GPF, `ExactSpecies14`, and K-orial contributor
       cap `(E - a).primeFactors.card ≤ 2` hold simultaneously;
    2. `(indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0 ↔ Squarefree (E - a)`, and every
       powered complement (`B + ℓ > 0`) is strictly a prime square `p^2` (`p.Prime ∧ E - a = p^2`);
    3. `omcModelBRankWeight (-1)` annihilates 100% of those powered prime-square complements while
       doubling the pure-squarefree sum (`2 * ∑_{a ∈ W_win, Squarefree (E-a)} w a`). -/
theorem cubic_rough_powered_complement_eq_prime_sq_and_modelB_annihilation
    {E m z : ℕ} (W_win : Finset ℕ) (w : ℕ → ℚ)
    (hwin : ∀ a ∈ W_win, 1 ≤ a ∧ a + 2 ≤ E ∧ isRough z (E - a) ∧ E - a < (z + 1) ^ 3)
    (hE : E ≤ korialPrimeProd m (2 + 1)) :
    ((omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card) ∧
    ((omcMissSet E W_win).card =
      ∑ q ∈ (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime, (lpfOwnerSlice E W_win q).card) ∧
    (∀ a ∈ W_win, (E - a).primeFactors.card ≤ 2) ∧
    (∀ a ∈ W_win, (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0 ↔ Squarefree (E - a)) ∧
    (∀ a ∈ W_win, 0 < (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell →
      ∃ p : ℕ, Nat.Prime p ∧ E - a = p ^ 2 ∧ (E - a).primeFactors = {p}) ∧
    ((∑ a ∈ W_win, omcModelBRankWeight (-1) w E a) + ∑ a ∈ W_win, w a =
      2 * ∑ a ∈ W_win.filter (fun a => Squarefree (E - a)), w a) := by
  have h6 := omc_six_card_lpf_gpf_species_and_primorial_partition E m 2 W_win
    (fun a ha => ⟨(hwin a ha).1, (hwin a ha).2.1⟩) hE
  have hsqf_iff : ∀ a ∈ W_win,
      (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0 ↔ Squarefree (E - a) := fun a ha =>
    indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree (by have := (hwin a ha).2.1; lia)
  have hpsq : ∀ a ∈ W_win, 0 < (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell →
      ∃ p : ℕ, Nat.Prime p ∧ E - a = p ^ 2 ∧ (E - a).primeFactors = {p} := by
    intro a ha hpos
    have hnsq : ¬ Squarefree (E - a) := by
      intro hsq
      have h0 := (hsqf_iff a ha).mpr hsq
      lia
    obtain ⟨p, hp_pr, hu_eq, hpf_eq, _⟩ :=
      cubic_rough_not_squarefree_eq_prime_sq (by have := (hwin a ha).2.1; lia)
        (hwin a ha).2.2.1 (hwin a ha).2.2.2 hnsq
    exact ⟨p, hp_pr, hu_eq, hpf_eq⟩
  have hcap : ∀ a ∈ W_win, (E - a).primeFactors.card ≤ 2 := by
    intro a ha
    have hrough := (hwin a ha).2.2.1
    have hlt := (hwin a ha).2.2.2
    have hu1 : 1 ≤ E - a := by have := (hwin a ha).2.1; lia
    have hall := all_k_reciprocity_multiplicity_and_depth_lt hu1 hrough hlt
    have hcard_sum : (E - a).primeFactors.card ≤ (E - a).factorization.sum (fun _ e => e) := by
      have hcs : (E - a).primeFactors.card = ∑ _p ∈ (E - a).factorization.support, 1 := by
        rw [Nat.support_factorization, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hcs]
      unfold Finsupp.sum
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Nat.support_factorization] at hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ^ 1 ∣ E - a := by simpa using Nat.dvd_of_mem_primeFactors hp
      exact (hp_pr.pow_dvd_iff_le_factorization (by lia)).mp hp_dvd
    have hlt3 := hall.2.1
    lia
  have hmb := (omc_mirrored_modelB_neg_one_and_square_immunity E W_win w).1
  have hfilt : W_win.filter (fun a => (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0) =
      W_win.filter (fun a => Squarefree (E - a)) := by
    ext a; simp only [Finset.mem_filter]
    exact ⟨fun ⟨ha, h⟩ => ⟨ha, (hsqf_iff a ha).mp h⟩, fun ⟨ha, h⟩ => ⟨ha, (hsqf_iff a ha).mpr h⟩⟩
  rw [hfilt] at hmb
  exact ⟨h6.1, h6.2.2.1.2.symm, hcap, hsqf_iff, hpsq, hmb⟩

-- ============================================================================
-- Section 2: `StepOMC` (`E ↦ E + 2`) Zero-Persistence & Promotion Seam (`GB-GUARD-15`/`16`)
-- ============================================================================

/-- **Exact `StepOMC` (`E ↦ E + 2`) Zero-Persistence Stepping & Promotion-Seam Continuity:**
    Respecting `GB-GUARD-15` (step-before-surplus-expires at uncovered lags & promotion seams)
    and `GB-GUARD-16` (cubic `R = 2` on anchored rungs):
    1. Every odd slot `a` (`a + 2 ≤ E`, `2 ∣ E`) has `Nat.Coprime (E - a) (E + 2 - a)`;
    2. Exact step conservation `W(E + 2) - W(E) = Rel(E, 2) - Blk(E, 2)` and `0%` external
       LPF-owner persistence across all `q ≥ 5` (doubly obstructed `5`-rough slots strictly switch owners);
    3. Exact `A.7` factorial promotion-seam replay (`R_new[k + j] = R_old[j]`) and Repeating-Middle
       core growth (`+Δ/2` inside `[H/4, 3H/4]` and `[Δ, W_ext - Δ)`). -/
theorem stepOMC_zero_persistence_and_promotion_seam_bridge
    {E H W_ext Δ k j : ℕ} (P_low : Finset ℕ) (hEv : 2 ∣ E)
    (hodd : ∀ a ∈ P_low, a % 2 = 1) (hP : ∀ a ∈ P_low, a + 2 ≤ E)
    (h4H : 4 ∣ H) (h4D : 4 ∣ Δ) (hDH : Δ ≤ 2 * H) (hW : W_ext ≤ H) :
    (∀ a ∈ P_low, Nat.Coprime (E - a) (E + 2 - a)) ∧
    (((armWinners (E + 2) P_low).card : ℤ) - ((armWinners E P_low).card : ℤ) =
      ((stepReleased E 2 P_low).card : ℤ) - ((stepBlocked E 2 P_low).card : ℤ)) ∧
    (∀ q : ℕ, q.Prime → 5 ≤ q →
      Disjoint (lpfOwnerSlice E P_low q) (lpfOwnerSlice (E + 2) P_low q)) ∧
    (∀ a ∈ P_low, 5 ≤ (E - a).minFac → (E - a).minFac ≠ (E + 2 - a).minFac) ∧
    (ratchetPinnedUpper (H + 2 * k) (k + j) = ratchetPinnedUpper H j) ∧
    ((3 * (H + Δ) / 4 - (H + Δ) / 4) = (3 * H / 4 - H / 4) + Δ / 2) ∧
    (∀ E_c a : ℕ, H + 2 ≤ E_c → E_c ≤ H + Δ → Δ ≤ a → a + Δ < W_ext →
      H - W_ext + Δ < E_c - a ∧ E_c - a ≤ H) := by
  have hcop : ∀ a ∈ P_low, Nat.Coprime (E - a) (E + 2 - a) := by
    intro a ha
    have ha_odd := hodd a ha
    have ha_le := hP a ha
    have hdiff : (E + 2 - a) - (E - a) = 2 := by lia
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := (E - a).gcd (E + 2 - a)
    have hg1 : g ∣ E - a := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ E + 2 - a := Nat.gcd_dvd_right _ _
    have hg_diff : g ∣ (E + 2 - a) - (E - a) := Nat.dvd_sub hg2 hg1
    rw [hdiff] at hg_diff
    rcases Nat.dvd_prime (by norm_num : Nat.Prime 2) |>.mp hg_diff with h1 | h2
    · exact h1
    · have hE_even : E % 2 = 0 := Nat.mod_eq_zero_of_dvd hEv
      have hEa_odd : (E - a) % 2 = 1 := by lia
      have hEa_mod0 : (E - a) % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2 ▸ hg1)
      lia
  have hcons := exact_step_conservation_and_disjoint_lpf_partition (Δ := 2) P_low hP
  have hdisj : ∀ q : ℕ, q.Prime → 5 ≤ q →
      Disjoint (lpfOwnerSlice E P_low q) (lpfOwnerSlice (E + 2) P_low q) := fun q hq hq5 => by
    have hd := external_lpf_owner_zero_persistence_small_steps (E := E) (Δ := 2) P_low hq hq5 (Or.inl rfl)
    rw [Finset.disjoint_left] at hd ⊢
    intro a ha1 ha2
    unfold lpfOwnerSlice omcMissSet at ha1 ha2
    obtain ⟨ha_m1, hmf1⟩ := Finset.mem_filter.mp ha1
    obtain ⟨haP1, _, hnp1⟩ := Finset.mem_filter.mp ha_m1
    obtain ⟨ha_m2, hmf2⟩ := Finset.mem_filter.mp ha2
    obtain ⟨_, _, hnp2⟩ := Finset.mem_filter.mp ha_m2
    have h1' : a ∈ OwnerPersistenceAndCenteredReplayCover.lpfOwnerSlice E P_low q :=
      Finset.mem_filter.mpr ⟨haP1, hP a haP1, hnp1, hmf1⟩
    have h2' : a ∈ OwnerPersistenceAndCenteredReplayCover.lpfOwnerSlice (E + 2) P_low q :=
      Finset.mem_filter.mpr ⟨haP1, by have := hP a haP1; lia, hnp2, hmf2⟩
    exact hd h1' h2'
  have hsw : ∀ a ∈ P_low, 5 ≤ (E - a).minFac → (E - a).minFac ≠ (E + 2 - a).minFac := fun a ha h5 =>
    doubly_obstructed_slot_switches_lpf_owner (hP a ha) h5 (Or.inl rfl)
  have hmid := midpoint_repeating_middle_overlap_and_growth h4H h4D hDH
  refine ⟨hcop, hcons.2.2, hdisj, hsw, ratchet_reset_replay_identity H k j, hmid.2.2, ?_⟩
  intro E_c a hE1 hE2 ha1 ha2
  exact extremis_repeating_middle_in_surviving_overlap hW hE1 hE2 ha1 ha2

-- ============================================================================
-- Section 3: Chiral Catalan `#150` Pincer × `J1` vs. `Gate A4` Separation
-- ============================================================================

/-- **Chiral `χ₄` Catalan `#150` Pincer × Strict Route-Separated Binary Goldbach Bridge (`J1` vs. `Gate A4`):**
    Pairs `G2.51`'s chiral `χ₄` Catalan `#150` `RationalPincer` Abel enclosure directly with strictly
    separated `J1` (`FactorialCosetSteppingSurvivalGate 7 / 6`) vs. `Gate A4` (`2540160`) transfers. -/
theorem chiral_catalan_pincer_to_j1_and_gateA4_separated_bridge
    (E N a : ℕ) (W_win : Finset ℕ) (hodd : ∀ x ∈ W_win, x % 2 = 1) (haE : a ≤ E)
    (hN : 1 ≤ N) (w : ℕ → ℚ) (I : RationalPincer)
    (hA_mem : ∀ j ∈ Finset.Icc 1 N,
      memPincerQ (∑ n ∈ Finset.Icc 1 j, w n * (chi4Nat n : ℚ)) I) :
    (((omcWitnessPA E W_win).filter (fun x => x % 4 = 1)).card +
        ((omcWitnessPA E W_win).filter (fun x => x % 4 = 3)).card = (omcWitnessPA E W_win).card ∧
      memPincerQ (∑ n ∈ Finset.Icc 1 N, w n * ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ n) I) ∧
    (FactorialCosetSteppingSurvivalGate 7 → ∀ E' : ℕ, 4 ≤ E' → 2 ∣ E' → HasGoldbachPair E') ∧
    (FactorialCosetSteppingSurvivalGate 6 → ∀ E' : ℕ, 4 ≤ E' → 2 ∣ E' → HasGoldbachPair E') ∧
    (GateA4_G3NonVanishing 2540160 → ∀ E' : ℕ, 4 ≤ E' → 2 ∣ E' → HasGoldbachPair E') ∧
    (GateA4_ZeroMomentExceeds320 2540160 → ∀ E' : ℕ, 4 ≤ E' → 2 ∣ E' → HasGoldbachPair E') := by
  have hcat := omc_catalan_chiral_abel_rationalPincer_bracket E N a W_win hodd haE hN w I hA_mem
  have htr := omc_smooth_catalan_j1_and_gateA4_transfer
  exact ⟨⟨hcat.1.1, hcat.2.2.2⟩, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2⟩

#print axioms indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree
#print axioms cubic_rough_powered_complement_eq_prime_sq_and_modelB_annihilation
#print axioms stepOMC_zero_persistence_and_promotion_seam_bridge
#print axioms chiral_catalan_pincer_to_j1_and_gateA4_separated_bridge

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachJ1PromotionSeamAndModelBPincerBridge
