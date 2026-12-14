module

public import Goldbach.Research.PairedContinuation.Rewire2PlacedShadowAndC3HyperbolaBridge
public import Goldbach.Research.PairedContinuation.OMCPureRatchetCore
public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import Operations.OMC.OMC5iBER_Definition
public import Operations.MUR.MURsummation
public import Operations.OvercomingSelbergParity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire3PlacedShadowOMCMURShieldBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource (factorialExec)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (depthBand)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (ProperFlicker)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
  (vpNat vpNat_spec)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
  (mirroredJointPulse mirroredGram mirroredGram_eq_jointPulse_expansion
   minimalLockAnchor minimalLockAnchor_valuation_lock)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
  (mirroredTailCoeff mirroredGram_row_span_le_v_add_two mirroredGram_eq_zero_of_both_gt
   mirroredGram_eq_zero_of_not_dvd mirrored_joint_block_gram_psd)
open ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition
  (omcStrictOddPrimeSources omcStrictFirstOwnerSlice
   omc_fundamental_obstruction_conservation_and_adapterA)
open ExactFlickerTheorem.Operations.MUR.MURsummation
  (murAdmissibleRadiiGe7 FiveTermMURLedger mkFiveTermMURLedger
   fiveTerm_and_twoTier_mur_ledger_conservation)
open ExactFlickerTheorem.Operations.OvercomingSelbergParity
  (bilateralOmegaExcess ParityBypassCertificate GroundedParityBypassCertificate
   bilateralOmegaExcess_eq_zero_iff_pa_pair osp06_winners_pos_of_parity_bypass)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37 (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore
  (omcLowerPrimes omcUpperPrimes omcWitnessPA omcMissSet omcCCSet lpfOwnerSlice chi4Sign
   omcChiralSignedCount omc_six_cardinality_conservation disjoint_lpf_owner_partition
   midpoint_repeating_middle_overlap_and_growth
   binary_goldbach_of_factorial_coset_stepping_above_fact6_sq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire2PlacedShadowAndC3HyperbolaBridge
  (PlacedShadowWitness mkPlacedShadowWitness mkPlacedShadowWitness_x
   placedShadow_structural_invariants placedShadow_clock_stride_and_quad_diff)

@[expose] public section

/-!
# Rewire 3 — Placed Shadow OMC, Mirrored Valuation Gram, MUR Shield & Tail 8 Intersection Bridge

Pure discrete `ℕ / ℤ` consolidation bridge uniting:
1. Bilateral `PlacedShadowWitness` OMC carrier with chiral `W^+ / W^-` split, full 6-cardinality
   conservation, and strict disjoint Pven owner (`q > 2`, empty `q = 2` slice) conservation;
2. Mirrored valuation Gram bridge wiring `PlacedShadowWitness` carriers into `#167` joint-pulse
   expansion and minimal anchor valuation lock plus `#169` rank-`≤ v_p(E) + 2` collapse and PSD;
3. Unified `#096` `FiveTermMURLedger`, `#097` `GroundedParityBypassCertificate` /
   `ParityBypassCertificate`, and `OMCPureRatchetCore` (`FactorialCosetOMCRatchet` core) `J1` shield;
4. Layered Tail 8 witness-preserving intersection `S_cof ∩ S_ph` conservation theorem and explicit
   pure-`ℕ` counterexample separating scalar `min(|S_cof|, |S_ph|)` from `|S_cof ∩ S_ph|`.
-/

-- Section 1: Bilateral Placed-Shadow OMC Carrier, Chiral `W^±` & Disjoint Pvens

/-- Bilateral placed-shadow Goldbach pair `(lo, hi)` summing to `E = lo.x + hi.x`. -/
structure BilateralPlacedShadowPair (A dL dU E : ℕ) where
  lo : PlacedShadowWitness A dL
  hi : PlacedShadowWitness A dU
  h_sum : lo.x + hi.x = E

/-- Canonical constructor placing `(a, E - a)` onto bilateral wave-shear coordinates. -/
def mkBilateralPlacedShadowPair (A dL dU E a : ℕ) (hA : 1 ≤ A) (hdL : 1 ≤ dL) (hdU : 1 ≤ dU)
    (ha1 : 1 ≤ a) (ha_lt : a < E) (dLL dLR dUL dUR : ℤ) :
    BilateralPlacedShadowPair A dL dU E where
  lo := mkPlacedShadowWitness A dL a hA hdL ha1 dLL dLR
  hi := mkPlacedShadowWitness A dU (E - a) hA hdU (Nat.sub_pos_of_lt ha_lt) dUL dUR
  h_sum := by rw [mkPlacedShadowWitness_x, mkPlacedShadowWitness_x, Nat.add_sub_of_le (le_of_lt ha_lt)]

/-- Positive chiral lane `W^+ = {a ∈ W_win | a ≡ 1 (mod 4)}`. -/
def chiralPlusLane (W_win : Finset ℕ) : Finset ℕ := W_win.filter (fun a => a % 4 = 1)

/-- Negative chiral lane `W^- = {a ∈ W_win | a ≡ 3 (mod 4)}`. -/
def chiralMinusLane (W_win : Finset ℕ) : Finset ℕ := W_win.filter (fun a => a % 4 = 3)

private theorem odd_mod_four_eq_one_or_three {a : ℕ} (hodd : a % 2 = 1) :
    a % 4 = 1 ∨ a % 4 = 3 := by
  have hlt4 : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hm2 : (a % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd a (⟨2, rfl⟩ : 2 ∣ 4)]; exact hodd
  match h : a % 4 with
  | 0 => rw [h] at hm2; norm_num at hm2
  | 1 => exact Or.inl rfl
  | 2 => rw [h] at hm2; norm_num at hm2
  | 3 => exact Or.inr rfl
  | k + 4 => rw [h] at hlt4; linarith

private theorem odd_sub_of_even_sub_odd {E a : ℕ} (hE : E % 2 = 0) (ha : a % 2 = 1) (hle : a ≤ E) :
    (E - a) % 2 = 1 := by
  have hmod : ((E - a) % 2 + a % 2) % 2 = 0 := by rw [← Nat.add_mod, Nat.sub_add_cancel hle, hE]
  rcases Nat.mod_two_eq_zero_or_one (E - a) with h0 | h1
  · rw [h0, ha] at hmod; norm_num at hmod
  · exact h1

/-- **Bilateral Placed-Shadow OMC Carrier Theorem:**
    Establishes the exact disjoint chiral `W^+ ⊔ W^-` decomposition, `omcChiralSignedCount`
    difference, full 6-cardinality OMC conservation overall and on both chiral lanes, and
    bilateral placed-shadow `P_A × P_A` lifting on any odd-endpoint carrier `W_win`. -/
theorem placedShadow_bilateral_omc_carrier {A E : ℕ} (hA : 1 ≤ A) (W_win : Finset ℕ)
    (hodd : ∀ a ∈ W_win, a % 2 = 1) (hbounds : ∀ a ∈ W_win, 1 ≤ a ∧ a < E) :
    Disjoint (chiralPlusLane W_win) (chiralMinusLane W_win) ∧
    chiralPlusLane W_win ∪ chiralMinusLane W_win = W_win ∧
    W_win.card = (chiralPlusLane W_win).card + (chiralMinusLane W_win).card ∧
    omcChiralSignedCount E W_win =
      ((omcWitnessPA E (chiralPlusLane W_win)).card : ℤ) -
        ((omcWitnessPA E (chiralMinusLane W_win)).card : ℤ) ∧
    ((omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card ∧
      (omcWitnessPA E W_win).card + W_win.card =
        (omcLowerPrimes W_win).card + (omcUpperPrimes E W_win).card + (omcCCSet E W_win).card) ∧
    ((omcLowerPrimes (chiralPlusLane W_win)).card =
        (omcWitnessPA E (chiralPlusLane W_win)).card + (omcMissSet E (chiralPlusLane W_win)).card ∧
      (omcLowerPrimes (chiralMinusLane W_win)).card =
        (omcWitnessPA E (chiralMinusLane W_win)).card + (omcMissSet E (chiralMinusLane W_win)).card) ∧
    (∀ a ∈ W_win, ∃ P : BilateralPlacedShadowPair A 1 1 E,
      P.lo.x = a ∧ P.hi.x = E - a ∧
      (2 ≤ a → 2 ≤ E - a → (a ∈ omcWitnessPA E W_win ↔ P.lo.newtonCh = .PA ∧ P.hi.newtonCh = .PA))) := by
  have hdisj : Disjoint (chiralPlusLane W_win) (chiralMinusLane W_win) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hunion : chiralPlusLane W_win ∪ chiralMinusLane W_win = W_win := by
    ext a; simp only [chiralPlusLane, chiralMinusLane, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun ha => ?_⟩
    rcases odd_mod_four_eq_one_or_three (hodd a ha) with h1 | h3
    · exact Or.inl ⟨ha, h1⟩
    · exact Or.inr ⟨ha, h3⟩
  have hcard : W_win.card = (chiralPlusLane W_win).card + (chiralMinusLane W_win).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hchiral : omcChiralSignedCount E W_win =
      ((omcWitnessPA E (chiralPlusLane W_win)).card : ℤ) - ((omcWitnessPA E (chiralMinusLane W_win)).card : ℤ) := by
    have hdisjW : Disjoint (omcWitnessPA E (chiralPlusLane W_win)) (omcWitnessPA E (chiralMinusLane W_win)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hunionW : omcWitnessPA E W_win =
        omcWitnessPA E (chiralPlusLane W_win) ∪ omcWitnessPA E (chiralMinusLane W_win) := by
      ext a; simp only [omcWitnessPA, chiralPlusLane, chiralMinusLane, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun ⟨ha, hp⟩ => ?_, by rintro (⟨⟨ha, _⟩, hp⟩ | ⟨⟨ha, _⟩, hp⟩) <;> exact ⟨ha, hp⟩⟩
      rcases odd_mod_four_eq_one_or_three (hodd a ha) with h1 | h3
      · exact Or.inl ⟨⟨ha, h1⟩, hp⟩
      · exact Or.inr ⟨⟨ha, h3⟩, hp⟩
    unfold omcChiralSignedCount; rw [hunionW, Finset.sum_union hdisjW]
    have hplus : (∑ a ∈ omcWitnessPA E (chiralPlusLane W_win), chi4Sign a) =
        ((omcWitnessPA E (chiralPlusLane W_win)).card : ℤ) := by
      have hcongr : (∑ a ∈ omcWitnessPA E (chiralPlusLane W_win), chi4Sign a) =
          ∑ _a ∈ omcWitnessPA E (chiralPlusLane W_win), (1 : ℤ) :=
        Finset.sum_congr rfl fun a ha => by
          unfold chi4Sign; rw [ite_eq_left (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hminus : (∑ a ∈ omcWitnessPA E (chiralMinusLane W_win), chi4Sign a) =
        -((omcWitnessPA E (chiralMinusLane W_win)).card : ℤ) := by
      have hcongr : (∑ a ∈ omcWitnessPA E (chiralMinusLane W_win), chi4Sign a) =
          ∑ _a ∈ omcWitnessPA E (chiralMinusLane W_win), (-1 : ℤ) :=
        Finset.sum_congr rfl fun a ha => by
          have h3 : a % 4 = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          unfold chi4Sign; rw [ite_eq_right (fun h => by linarith), ite_eq_left h3]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hplus, hminus]; ring
  refine ⟨hdisj, hunion, hcard, hchiral, omc_six_cardinality_conservation E W_win,
    ⟨(omc_six_cardinality_conservation E (chiralPlusLane W_win)).1,
      (omc_six_cardinality_conservation E (chiralMinusLane W_win)).1⟩, ?_⟩
  intro a ha; obtain ⟨ha1, halt⟩ := hbounds a ha
  refine ⟨mkBilateralPlacedShadowPair A 1 1 E a hA le_rfl le_rfl ha1 halt 0 0 0 0,
    mkPlacedShadowWitness_x A 1 a hA le_rfl ha1 0 0,
    mkPlacedShadowWitness_x A 1 (E - a) hA le_rfl (Nat.sub_pos_of_lt halt) 0 0, ?_⟩
  intro ha2 hea2
  set P := mkBilateralPlacedShadowPair A 1 1 E a hA le_rfl le_rfl ha1 halt 0 0 0 0
  have hxL : P.lo.x = a := mkPlacedShadowWitness_x A 1 a hA le_rfl ha1 0 0
  have hxU : P.hi.x = E - a := mkPlacedShadowWitness_x A 1 (E - a) hA le_rfl (Nat.sub_pos_of_lt halt) 0 0
  have hPA_L : P.lo.newtonCh = .PA ↔ Nat.Prime a := by
    have h := ((placedShadow_structural_invariants P.lo).2.2.2.2.2.2 (hxL.symm ▸ ha2)).1; rwa [hxL] at h
  have hPA_U : P.hi.newtonCh = .PA ↔ Nat.Prime (E - a) := by
    have h := ((placedShadow_structural_invariants P.hi).2.2.2.2.2.2 (hxU.symm ▸ hea2)).1; rwa [hxU] at h
  rw [hPA_L, hPA_U]; unfold omcWitnessPA; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-- **Disjoint Pven Owner Conservation Theorem (`q > 2` Only):**
    The `q = 2` owner slice is strictly empty, disjoint Pven owners `q ∈ [3, ⌊√E⌋]` partition
    `omcMissSet E W_win`, every missed pair lifts to an upper `PlacedShadowWitness A q` with
    active `ProperFlicker q (E - a)` and `q ≤ u_cof`, and `#086` strict-half conservation holds. -/
theorem placedShadow_disjoint_pven_conservation {A E : ℕ} (hA : 1 ≤ A) (hE_even : E % 2 = 0)
    (W_win : Finset ℕ) (hodd : ∀ a ∈ W_win, a % 2 = 1) (hwin : ∀ a ∈ W_win, a + 2 ≤ E) :
    let Q_pven := (Finset.Icc 3 (Nat.sqrt E)).filter Nat.Prime
    lpfOwnerSlice E W_win 2 = ∅ ∧
    (Q_pven : Set ℕ).PairwiseDisjoint (lpfOwnerSlice E W_win) ∧
    (∑ q ∈ Q_pven, (lpfOwnerSlice E W_win q).card) = (omcMissSet E W_win).card ∧
    (omcWitnessPA E W_win).card + (∑ q ∈ Q_pven, (lpfOwnerSlice E W_win q).card) =
      (omcLowerPrimes W_win).card ∧
    (∀ q ∈ Q_pven, ∀ a ∈ lpfOwnerSlice E W_win q,
      ∃ hi : PlacedShadowWitness A q,
        hi.x = E - a ∧ hi.ws.isZeroFiberHit ∧ ProperFlicker q hi.x ∧ q ≤ hi.ws.u_cof) ∧
    (∀ M : ℕ, 5 ≤ M → E = 2 * M →
      (omcStrictOddPrimeSources M).card =
        ((omcStrictOddPrimeSources M).filter (fun p => Nat.Prime (2 * M - p))).card +
          ∑ q ∈ (Finset.Icc 3 (isqrtExec (2 * M))).filter Nat.Prime,
            (omcStrictFirstOwnerSlice M q).card) := by
  dsimp only
  set Q_pven := (Finset.Icc 3 (Nat.sqrt E)).filter Nat.Prime
  set Q_all := (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime
  have h2_empty : lpfOwnerSlice E W_win 2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    obtain ⟨ha_miss, hmin2⟩ := Finset.mem_filter.mp ha
    have ha_w : a ∈ W_win := (Finset.mem_filter.mp ha_miss).1
    have hodd_up : (E - a) % 2 = 1 := odd_sub_of_even_sub_odd hE_even (hodd a ha_w) (by linarith [hwin a ha_w])
    have hmod0 : (E - a) % 2 = 0 := Nat.mod_eq_zero_of_dvd (hmin2 ▸ Nat.minFac_dvd (E - a))
    linarith
  obtain ⟨hdisj_all, hsum_all, hcons_all⟩ := disjoint_lpf_owner_partition hwin
  have hsub_pven : Q_pven ⊆ Q_all := fun q hq => by
    obtain ⟨hicc, hqp⟩ := Finset.mem_filter.mp hq; obtain ⟨h3, hsq⟩ := Finset.mem_Icc.mp hicc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, hsq⟩, hqp⟩
  have hsum_eq : (∑ q ∈ Q_pven, (lpfOwnerSlice E W_win q).card) =
      ∑ q ∈ Q_all, (lpfOwnerSlice E W_win q).card := by
    rcases lt_or_ge (Nat.sqrt E) 2 with hlt2 | hge2
    · have hQ1 : Q_pven = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hq => by
        linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2]
      have hQ2 : Q_all = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hq => by
        linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2]
      rw [hQ1, hQ2]
    · have hins : Q_all = insert 2 Q_pven := by
        ext q; simp only [Q_all, Q_pven, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h2, hsq⟩, hqp⟩
          rcases eq_or_lt_of_le h2 with rfl | hgt2
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨Nat.succ_le_of_lt hgt2, hsq⟩, hqp⟩
        · rintro (rfl | ⟨⟨h3, hsq⟩, hqp⟩)
          · exact ⟨⟨le_rfl, hge2⟩, Nat.prime_two⟩
          · exact ⟨⟨by linarith, hsq⟩, hqp⟩
      have h2_not : 2 ∉ Q_pven := fun h => by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1]
      rw [hins, Finset.sum_insert h2_not, h2_empty, Finset.card_empty, zero_add]
  refine ⟨h2_empty, hdisj_all.subset (Finset.coe_subset.mpr hsub_pven), hsum_eq.trans hsum_all,
    by rw [hsum_eq]; exact hcons_all, ?_, fun M hM _ =>
      (omc_fundamental_obstruction_conservation_and_adapterA (M := M) (c := 2) (q := 2) hM le_rfl le_rfl).2.2.2.1⟩
  intro q hq a ha
  have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
  obtain ⟨ha_miss, hminq⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha_w, _, hnp_up⟩ := Finset.mem_filter.mp ha_miss
  have hup2 : 2 ≤ E - a := Nat.le_sub_of_add_le (by linarith [hwin a ha_w])
  have hq_sq : q * q ≤ E - a := by rw [← hminq]; simpa [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < E - a) hnp_up
  have hpf : ProperFlicker q (E - a) := ⟨hq_pr, hminq ▸ Nat.minFac_dvd (E - a), hq_sq⟩
  let hi := mkPlacedShadowWitness A q (E - a) hA hq_pr.pos (by linarith) 0 0
  have hhi_x : hi.x = E - a := mkPlacedShadowWitness_x A q (E - a) hA hq_pr.pos (by linarith) 0 0
  have hpf_hi : ProperFlicker q hi.x := hhi_x.symm ▸ hpf
  have hiff := ((placedShadow_clock_stride_and_quad_diff hi 1 2 0 0 1 0 0).2.2.2.1 hq_pr).mp hpf_hi
  exact ⟨hi, hhi_x, hiff.1, hpf_hi, hiff.2⟩

-- Section 2: Mirrored Valuation Gram Rank-`≤ v_p(E) + 2` Bridge (`#167` & `#169`)

/-- **Placed-Shadow Mirrored Valuation Gram Bridge (`#167` + `#169`):**
    Wires any finite family of `PlacedShadowWitness A d` carriers into `#167`'s joint-pulse
    expansion and minimal anchor valuation lock plus `#169`'s rank-`≤ v_p(E) + 2` row-span
    collapse, outer vanishing, coprime rank-`≤ 2` collapse, and joint block PSD. -/
theorem placedShadow_mirrored_gram_bridge {A d p E : ℕ} (K : ℕ)
    (hE : 1 ≤ E) (hp : Nat.Prime p) (S : Finset ℕ) (wOf : ℕ → PlacedShadowWitness A d) :
    let S_Z : Finset ℤ := S.image (fun n => ((wOf n).x : ℤ))
    let v := vpNat p E
    (∀ k l : ℕ, mirroredGram S_Z (E : ℤ) p k l =
      (p : ℤ) ^ 2 * mirroredJointPulse S_Z (E : ℤ) p (k + 1) (l + 1) -
      (p : ℤ) * mirroredJointPulse S_Z (E : ℤ) p (k + 1) l -
      (p : ℤ) * mirroredJointPulse S_Z (E : ℤ) p k (l + 1) +
      mirroredJointPulse S_Z (E : ℤ) p k l) ∧
    (∀ k : ℕ, ∃ (c : ℕ → ℤ) (ct : ℤ), ∀ l : ℕ,
      mirroredGram S_Z (E : ℤ) p k l =
        (∑ r ∈ Finset.range (v + 1), c r * mirroredGram S_Z (E : ℤ) p r l) +
          ct * mirroredTailCoeff p v l) ∧
    (∀ k l : ℕ, v < k → v < l → mirroredGram S_Z (E : ℤ) p k l = 0) ∧
    (¬ p ∣ E → ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → mirroredGram S_Z (E : ℤ) p k l = 0) ∧
    (∀ u v_vec : ℕ → ℤ,
      0 ≤ (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            (∑ x ∈ S_Z, depthBand p k x * depthBand p l x) * u k * u l) +
          2 * (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            mirroredGram S_Z (E : ℤ) p k l * u k * v_vec l) +
          (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            (∑ x ∈ S_Z, depthBand p k ((E : ℤ) - x) * depthBand p l ((E : ℤ) - x)) *
              v_vec k * v_vec l)) ∧
    (∀ H B r t : ℕ, p ≤ H → 1 ≤ r → r ≤ B →
      vpNat p (t * minimalLockAnchor H B + r) = vpNat p r ∧
      (r < t * minimalLockAnchor H B → vpNat p (t * minimalLockAnchor H B - r) = vpNat p r)) := by
  dsimp only; set S_Z : Finset ℤ := S.image (fun n => ((wOf n).x : ℤ)); set v := vpNat p E
  have hvp_nat := vpNat_spec hp.two_le hE
  have hv_int : (p : ℤ) ^ v ∣ (E : ℤ) ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ (E : ℤ)) :=
    ⟨by rw [← Nat.cast_pow]; exact Int.natCast_dvd_natCast.mpr hvp_nat.1,
     fun hd => by rw [← Nat.cast_pow] at hd; exact hvp_nat.2 (Int.natCast_dvd_natCast.mp hd)⟩
  exact ⟨fun k l => mirroredGram_eq_jointPulse_expansion S_Z (E : ℤ) p k l,
    fun k => mirroredGram_row_span_le_v_add_two S_Z (E : ℤ) p v k hv_int,
    fun k l hk hl => mirroredGram_eq_zero_of_both_gt S_Z (E : ℤ) p v k l hv_int hk hl,
    fun hnd k l hk hl => mirroredGram_eq_zero_of_not_dvd S_Z (E : ℤ) p k l
      (fun h => hnd (Int.natCast_dvd_natCast.mp h)) hk hl,
    fun u v_vec => (mirrored_joint_block_gram_psd S_Z (E : ℤ) p K u v_vec).2,
    fun H B r t hpH hr1 hrB => minimalLockAnchor_valuation_lock hp hpH hr1 hrB⟩

-- Section 3: `#096` MUR Ledger, `#097` Parity Bypass & `J1` Ratchet Shield Bridge

/-- **Placed-Shadow MUR, Parity-Bypass & `J1` Coset-Ratchet Shield Bridge (`#096`, `#097`, `J1`):**
    Wires `#096` `FiveTermMURLedger` conservation to bilateral placed-shadow `P_A × P_A` pairs,
    upgrades strict OMC margins to `#097` `GroundedParityBypassCertificate` / `ParityBypassCertificate`,
    and closes all even `E ≥ 4` via `OMCPureRatchetCore` (`FactorialCosetOMCRatchet` core). -/
theorem placedShadow_mur_and_shield_bridge {A M : ℕ} (hA : 1 ≤ A) (hM : 7 ≤ M) :
    (∃ L : FiveTermMURLedger M,
      L.A_ge7 = (murAdmissibleRadiiGe7 M).card ∧
      L.G_ge7 = ((murAdmissibleRadiiGe7 M).filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))).card ∧
      L.I_bilateral + L.P_self + L.R_intra = L.I_div ∧
      L.G_ge7 + L.I_bilateral = L.A_ge7 + L.R_bilateral ∧
      L.G_ge7 + L.I_div = L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral) ∧
    (∀ r ∈ (murAdmissibleRadiiGe7 M).filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r)),
      ∃ P : BilateralPlacedShadowPair A 1 1 (2 * M),
        P.lo.x = M - r ∧ P.hi.x = M + r ∧
        P.lo.newtonCh = .PA ∧ P.hi.newtonCh = .PA ∧
        bilateralOmegaExcess P.lo.x P.hi.x = 0) ∧
    (∀ (E C_asym : ℕ) (W_win : Finset ℕ),
      (omcMissSet E W_win).card ≤ C_asym → C_asym < (omcLowerPrimes W_win).card →
      ∃ P : GroundedParityBypassCertificate,
        P.winnerSet = omcWitnessPA E W_win ∧ P.N_winners = (omcWitnessPA E W_win).card ∧
        1 ≤ P.N_winners ∧ (omcWitnessPA E W_win).Nonempty) ∧
    (∀ P : ParityBypassCertificate, 1 ≤ P.N_winners) ∧
    (∀ H Δ : ℕ, 4 ∣ H → 4 ∣ Δ → Δ ≤ 2 * H →
      (H + Δ) / 4 ≤ 3 * H / 4 ∧
      (3 * H / 4 - (H + Δ) / 4) = H / 2 - Δ / 4 ∧
      (3 * (H + Δ) / 4 - (H + Δ) / 4) = (3 * H / 4 - H / 4) + Δ / 2) ∧
    ((∀ E : ℕ, (factorialExec 6) ^ 2 ≤ E → 2 ∣ E →
        ∃ (W_win : Finset ℕ) (C_asym : ℕ), W_win ⊆ Finset.Icc 3 (E / 2) ∧
          (omcMissSet E W_win).card ≤ C_asym ∧ C_asym < (omcLowerPrimes W_win).card) →
      ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E) := by
  have hmur := (fiveTerm_and_twoTier_mur_ledger_conservation hM (mkFiveTermMURLedger M)).1
  have hbypass : ∀ (E C_asym : ℕ) (W_win : Finset ℕ),
      (omcMissSet E W_win).card ≤ C_asym → C_asym < (omcLowerPrimes W_win).card →
      ∃ P : GroundedParityBypassCertificate,
        P.winnerSet = omcWitnessPA E W_win ∧ P.N_winners = (omcWitnessPA E W_win).card ∧
        1 ≤ P.N_winners ∧ (omcWitnessPA E W_win).Nonempty := by
    intro E C_asym W_win hdom hmargin
    have hdisj : Disjoint (omcWitnessPA E W_win) (omcMissSet E W_win) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hsub : omcWitnessPA E W_win ⊆ omcLowerPrimes W_win := fun _ ha => by
      obtain ⟨haw, hpa, _⟩ := Finset.mem_filter.mp ha; exact Finset.mem_filter.mpr ⟨haw, hpa⟩
    let P : GroundedParityBypassCertificate :=
      { mechanism := .M2_TopDownQuotientShearSeparation, A_supply := (omcLowerPrimes W_win).card,
        C_credit := 0, O_actual := (omcMissSet E W_win).card, C_asym := C_asym,
        N_winners := (omcWitnessPA E W_win).card,
        h_conservation := by rw [add_zero]; exact (omc_six_cardinality_conservation E W_win).1.symm,
        h_asym_dom := hdom, h_strict_margin := by rw [add_zero]; exact hmargin,
        supplySet := omcLowerPrimes W_win, winnerSet := omcWitnessPA E W_win,
        obstructedSet := omcMissSet E W_win, h_disj_wo := hdisj, h_sub_w := hsub,
        h_card_sup := rfl, h_card_win := rfl, h_card_obs := rfl }
    have hpos : 1 ≤ P.N_winners := osp06_winners_pos_of_parity_bypass P.toParityBypassCertificate
    exact ⟨P, rfl, rfl, hpos, Finset.card_pos.mp hpos⟩
  refine ⟨?_, ?_, hbypass, osp06_winners_pos_of_parity_bypass,
    fun _ _ hH hD hle => midpoint_repeating_middle_overlap_and_growth hH hD hle, ?_⟩
  · obtain ⟨L, hLA, hLG, ht1, ht2, htot⟩ := hmur
    refine ⟨L, hLA, ?_, ht1, ht2, htot⟩
    refine hLG.trans (congrArg Finset.card ?_)
    ext r; simp only [Finset.mem_filter]; rfl
  · intro r hr; obtain ⟨hr_adm, hpL, hpU⟩ := Finset.mem_filter.mp hr
    have hr_lt : r < M - 6 := Finset.mem_range.mp (Finset.mem_filter.mp hr_adm).1
    have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
    have hlo_lt : M - r < 2 * M := by linarith [Nat.sub_le M r]
    have hsub_eq : 2 * M - (M - r) = M + r := by
      have hsub := Nat.sub_add_cancel (by linarith : r ≤ M); exact Nat.sub_eq_of_eq_add (by linarith)
    let P := mkBilateralPlacedShadowPair A 1 1 (2 * M) (M - r) hA le_rfl le_rfl hpL.pos hlo_lt 0 0 0 0
    have hxL : P.lo.x = M - r := mkPlacedShadowWitness_x A 1 (M - r) hA le_rfl hpL.pos 0 0
    have hxU : P.hi.x = M + r :=
      (mkPlacedShadowWitness_x A 1 (2 * M - (M - r)) hA le_rfl (Nat.sub_pos_of_lt hlo_lt) 0 0).trans hsub_eq
    have hPA_L : P.lo.newtonCh = .PA :=
      ((placedShadow_structural_invariants P.lo).2.2.2.2.2.2 (hxL.symm ▸ hpL.two_le)).1.mpr (hxL.symm ▸ hpL)
    have hPA_U : P.hi.newtonCh = .PA :=
      ((placedShadow_structural_invariants P.hi).2.2.2.2.2.2 (hxU.symm ▸ hpU.two_le)).1.mpr (hxU.symm ▸ hpU)
    have hex0 : bilateralOmegaExcess P.lo.x P.hi.x = 0 := by
      rw [hxL, hxU]; exact (bilateralOmegaExcess_eq_zero_iff_pa_pair hpL.two_le hpU.two_le).1.mpr ⟨hpL, hpU⟩
    exact ⟨P, hxL, hxU, hPA_L, hPA_U, hex0⟩
  · intro hmargin_all
    refine binary_goldbach_of_factorial_coset_stepping_above_fact6_sq fun E hE_sq hEven => ?_
    obtain ⟨W_win, C_asym, hsub, hdom, hlt⟩ := hmargin_all E hE_sq hEven
    obtain ⟨_, _, _, _, hne⟩ := hbypass E C_asym W_win hdom hlt
    exact ⟨W_win, hsub, hne⟩

-- Section 4: `v3.22` Layered Tail 8 Witness-Preserving Intersection `S_cof ∩ S_ph`

private theorem add_min_left_nat (a b c : ℕ) : a + min b c = min (a + b) (a + c) := by
  rcases le_total b c with hbc | hcb
  · rw [min_eq_left hbc, min_eq_left (Nat.add_le_add_left hbc a)]
  · rw [min_eq_right hcb, min_eq_right (Nat.add_le_add_left hcb a)]

/-- **`v3.22` Layered Tail 8 Witness-Preserving Intersection Conservation Theorem:**
    Exact witness preservation in `S_cof ∩ S_ph` (`0` witness loss), exact slack identity
    `min(|S_cof|, |S_ph|) = |S_cof ∩ S_ph| + min(|S_cof \ S_ph|, |S_ph \ S_cof|)`, and
    composite-cover floor dominance `|R| - min(|O_cof|, |O_ph|) ≤ |R| - |O_cof ∩ O_ph| ≤ |R \ (O_cof ∩ O_ph)|`. -/
theorem layered_tail8_intersection_conservation {α : Type*} [DecidableEq α]
    (R B W S_cof S_ph O_cof O_ph : Finset α) :
    (W ⊆ S_cof → W ⊆ S_ph →
      W ⊆ S_cof ∩ S_ph ∧ (W \ (S_cof ∩ S_ph)).card = 0 ∧ W.card ≤ (S_cof ∩ S_ph).card) ∧
    (S_cof ∩ S_ph).card + (S_cof ∪ S_ph).card = S_cof.card + S_ph.card ∧
    (S_cof ∩ S_ph).card + min (S_cof \ S_ph).card (S_ph \ S_cof).card = min S_cof.card S_ph.card ∧
    R.card - min O_cof.card O_ph.card ≤ R.card - (O_cof ∩ O_ph).card ∧
    R.card - (O_cof ∩ O_ph).card ≤ (R \ (O_cof ∩ O_ph)).card ∧
    ((O_cof ∩ O_ph) ∩ R = B →
      R \ (O_cof ∩ O_ph) = R \ B ∧ ((R \ B) \ (R \ (O_cof ∩ O_ph))).card = 0) := by
  have hsplit_l : (S_cof ∩ S_ph).card + (S_cof \ S_ph).card = S_cof.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter S_cof S_ph
  have hsplit_r : (S_cof ∩ S_ph).card + (S_ph \ S_cof).card = S_ph.card := by
    rw [add_comm, Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter S_ph S_cof
  have hmin_gap : (S_cof ∩ S_ph).card + min (S_cof \ S_ph).card (S_ph \ S_cof).card =
      min S_cof.card S_ph.card := by rw [add_min_left_nat, hsplit_l, hsplit_r]
  have hinter_le_min : (O_cof ∩ O_ph).card ≤ min O_cof.card O_ph.card :=
    le_min (Finset.card_le_card Finset.inter_subset_left) (Finset.card_le_card Finset.inter_subset_right)
  have hfloor2 : R.card - (O_cof ∩ O_ph).card ≤ (R \ (O_cof ∩ O_ph)).card := by
    have hsdiff := Finset.card_sdiff_add_card_inter R (O_cof ∩ O_ph)
    have hle := Finset.card_le_card (Finset.inter_subset_right : R ∩ (O_cof ∩ O_ph) ⊆ O_cof ∩ O_ph)
    exact Nat.sub_le_of_le_add (by linarith)
  refine ⟨fun h1 h2 => ?_, by rw [add_comm]; exact Finset.card_union_add_card_inter S_cof S_ph,
    hmin_gap, Nat.sub_le_sub_left hinter_le_min R.card, hfloor2, fun heq => ?_⟩
  · have hsub : W ⊆ S_cof ∩ S_ph := Finset.subset_inter h1 h2
    exact ⟨hsub, by rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty], Finset.card_le_card hsub⟩
  · have hrs : R \ (O_cof ∩ O_ph) = R \ B := by
      ext x; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨hxR, hxno⟩ => ⟨hxR, fun hxB => hxno (Finset.mem_inter.mp (heq.symm ▸ hxB)).1⟩,
        fun ⟨hxR, hxnB⟩ => ⟨hxR, fun hxo => hxnB (heq ▸ Finset.mem_inter.mpr ⟨hxo, hxR⟩)⟩⟩
    exact ⟨hrs, by rw [hrs, Finset.sdiff_self, Finset.card_empty]⟩

/-- **Explicit Pure-`ℕ` Counterexample (Scalar `min` vs. Exact Set Intersection `S_cof ∩ S_ph`):**
    On `R = {0, 1}`, `W = {0}`, `B = {1}`, `O_cof = {0, 1}`, `O_ph = {1, 2}`, scalar `min` yields
    `|R| - min(|O_cof|, |O_ph|) = 0 < 1 = |W|` (dropping witness `0`), while exact intersection
    `O_cof ∩ O_ph = {1}` yields `|R| - |O_cof ∩ O_ph| = 1 = |W|` with `0` witness loss; dually,
    `S_cof = {0, 2}`, `S_ph = {0, 3}` give `|S_cof ∩ S_ph| = 1 < 2 = min(|S_cof|, |S_ph|)` with `0` loss. -/
theorem layered_tail8_scalar_min_vs_intersection_counterexample :
    let R : Finset ℕ := {0, 1}
    let W : Finset ℕ := {0}
    let B : Finset ℕ := {1}
    let O_cof : Finset ℕ := {0, 1}
    let O_ph : Finset ℕ := {1, 2}
    let S_cof : Finset ℕ := {0, 2}
    let S_ph : Finset ℕ := {0, 3}
    B ⊆ O_cof ∧ B ⊆ O_ph ∧ O_cof ∩ O_ph = B ∧
    R \ (O_cof ∩ O_ph) = W ∧ (W \ (R \ (O_cof ∩ O_ph))).card = 0 ∧
    R.card - (O_cof ∩ O_ph).card = W.card ∧
    R.card - min O_cof.card O_ph.card = 0 ∧ R.card - min O_cof.card O_ph.card < W.card ∧
    W ⊆ S_cof ∧ W ⊆ S_ph ∧ S_cof ∩ S_ph = W ∧
    (W \ (S_cof ∩ S_ph)).card = 0 ∧ (S_cof ∩ S_ph).card < min S_cof.card S_ph.card := by
  intro R W B O_cof O_ph S_cof S_ph
  have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have h02 : (0 : ℕ) ∉ ({2} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have h03 : (0 : ℕ) ∉ ({3} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have hcard_R : R.card = 2 := by dsimp only [R]; rw [Finset.card_insert_of_notMem h01, Finset.card_singleton]
  have hcard_W : W.card = 1 := Finset.card_singleton 0
  have hcard_B : B.card = 1 := Finset.card_singleton 1
  have hcard_Ocof : O_cof.card = 2 := hcard_R
  have hcard_Oph : O_ph.card = 2 := by dsimp only [O_ph]; rw [Finset.card_insert_of_notMem h12, Finset.card_singleton]
  have hcard_Scof : S_cof.card = 2 := by dsimp only [S_cof]; rw [Finset.card_insert_of_notMem h02, Finset.card_singleton]
  have hcard_Sph : S_ph.card = 2 := by dsimp only [S_ph]; rw [Finset.card_insert_of_notMem h03, Finset.card_singleton]
  have hB_Ocof : B ⊆ O_cof := fun _ hx => by
    dsimp only [B, O_cof] at hx ⊢; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
  have hB_Oph : B ⊆ O_ph := fun _ hx => by
    dsimp only [B, O_ph] at hx ⊢; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self 1 {2}
  have hO_inter : O_cof ∩ O_ph = B := by
    ext x; simp only [O_cof, O_ph, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun e => by subst e; rcases h2 with h | h <;> norm_num at h) id,
      fun e => e ▸ ⟨Or.inr rfl, Or.inl rfl⟩⟩
  have hRsdiff : R \ (O_cof ∩ O_ph) = W := by
    rw [hO_inter]; ext x; simp only [R, B, W, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, hne⟩ => h1.elim id (fun e => False.elim (hne e)), fun e => by subst e; exact ⟨Or.inl rfl, by norm_num⟩⟩
  have hW_Scof : W ⊆ S_cof := fun _ hx => by
    dsimp only [W, S_cof] at hx ⊢; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self 0 {2}
  have hW_Sph : W ⊆ S_ph := fun _ hx => by
    dsimp only [W, S_ph] at hx ⊢; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self 0 {3}
  have hS_inter : S_cof ∩ S_ph = W := by
    ext x; simp only [S_cof, S_ph, W, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun e => by subst e; rcases h2 with h | h <;> norm_num at h),
      fun e => e ▸ ⟨Or.inl rfl, Or.inl rfl⟩⟩
  refine ⟨hB_Ocof, hB_Oph, hO_inter, hRsdiff, by rw [hRsdiff, Finset.sdiff_self, Finset.card_empty],
    by rw [hO_inter, hcard_R, hcard_B, hcard_W],
    by rw [hcard_R, hcard_Oph, min_self, Nat.sub_self],
    by rw [hcard_R, hcard_Oph, hcard_W, min_self, Nat.sub_self]; exact Nat.zero_lt_one,
    hW_Scof, hW_Sph, hS_inter, by rw [hS_inter, Finset.sdiff_self, Finset.card_empty],
    by rw [hS_inter, hcard_W, hcard_Scof, hcard_Sph, min_self]; exact Nat.lt_succ_self 1⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire3PlacedShadowOMCMURShieldBridge
