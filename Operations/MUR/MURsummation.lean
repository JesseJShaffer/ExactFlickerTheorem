module

public import Operations.MUR.MURWaveSymmetricSumRules
public import LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.MUR.MURsummation

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Aggregated MUR Sub-Half Prime-Lower Supply & Upper-Composite Owner Summation Record. -/
structure MURSummationLedger (M a b_hi : ℕ) where
  lowerPrimeRadii : Finset ℕ
  upperCompositeRadii : Finset ℕ
  goldbachWinnerRadii : Finset ℕ
  h_disj : Disjoint goldbachWinnerRadii upperCompositeRadii
  h_union : goldbachWinnerRadii ∪ upperCompositeRadii = lowerPrimeRadii

/-- **Certified Window-Selection Witness Package (`Window-Selection` §22 / §26):** -/
structure WindowSelectionCertificate (M : ℕ) where
  S : Finset ℕ
  J : Finset ℕ
  U_inc : ℕ
  L_ov : ℕ
  h_sub_carrier : S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
  h_stages_complete : OMC.OMCPairwiseOperations.modularActiveOddStages M ⊆ J
  h_inc_le : MURminWindowRules.windowRawProperIncidence M J S ≤ U_inc
  h_ov_le : L_ov ≤ MURminWindowRules.windowPriorOverlapCredit M J S
  h_strict_margin : U_inc < S.card + L_ov

/-- **Class 1 Universal Weighted MUR Mass Functional `M_w(S) = ∑_{x ∈ S} w(x)`:** -/
def murWeightedMass {α R : Type*} [AddCommMonoid R] (S : Finset α) (w : α → R) : R :=
  ∑ x ∈ S, w x

/-- **Class 19 Canonical `14`-Species & `13`-Non-Unit Endpoint-Pair Matrix Cells (`Double-Check #2`):** -/
def allExactSpecies14 : Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
  {.UNIT, .P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ,
   .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C}

def nonUnitExactSpecies13 : Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
  allExactSpecies14.erase .UNIT

def murEndpointSpeciesCell
    (M : ℕ) (S : Finset ℕ)
    (spL spU : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) : Finset ℕ :=
  S.filter (fun R =>
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - R) = spL ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + R) = spU)

/-- **Class 26 Pure-`ℚ` Paired `+2` Catalan Weight `B(x) = w_G(x) + w_G(x + 2)` (`0` `ℝ`!):** -/
def pairedCatalanStep2WeightQ (x : ℕ) : ℚ :=
  ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ x +
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (x + 2)

/-- **High-Scale Coprime-to-6 MUR Radius Finset (`r ∈ [0, M - 7]`, includes `r = 0` Homo-Rail Midpoints):** -/
def murAdmissibleRadiiGe7 (M : ℕ) : Finset ℕ :=
  (Finset.range (M - 6)).filter (fun r => Nat.Coprime (M - r) 6 ∧ Nat.Coprime (M + r) 6)

/-- **Active Odd Striker Primes `5 ≤ q ≤ isqrtExec (2 * M)` & Endpoint Striker Hit Count `d(z)`:** -/
noncomputable def activeOddStrikersGe5 (M : ℕ) : Finset ℕ :=
  (Finset.Icc 5 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter
    (fun q => q ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)

noncomputable def endpointStrikerHitCount (M z : ℕ) : ℕ :=
  ((activeOddStrikersGe5 M).filter (fun q => q ∣ z)).card

/-- **Subtraction-Free 5-Term Parent-Prime-Corrected & Two-Tier MUR Ledger:** -/
structure FiveTermMURLedger (M : ℕ) where
  A_ge7 : ℕ
  I_div : ℕ
  P_self : ℕ
  R_intra : ℕ
  I_bilateral : ℕ
  R_bilateral : ℕ
  G_ge7 : ℕ

noncomputable def mkFiveTermMURLedger (M : ℕ) : FiveTermMURLedger M :=
  let R := murAdmissibleRadiiGe7 M
  let isP := fun z => z ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  let dOf := endpointStrikerHitCount M
  { A_ge7 := R.card
    I_div := ∑ r ∈ R, (dOf (M - r) + dOf (M + r))
    P_self := (R.filter (fun r => isP (M - r) ∧ 1 ≤ dOf (M - r))).card +
              (R.filter (fun r => isP (M + r) ∧ 1 ≤ dOf (M + r))).card
    R_intra := (∑ r ∈ R.filter (fun r => ¬ isP (M - r)), (dOf (M - r) - 1)) +
               (∑ r ∈ R.filter (fun r => ¬ isP (M + r)), (dOf (M + r) - 1))
    I_bilateral := (R.filter (fun r => ¬ isP (M - r))).card + (R.filter (fun r => ¬ isP (M + r))).card
    R_bilateral := (R.filter (fun r => ¬ isP (M - r) ∧ ¬ isP (M + r))).card
    G_ge7 := (R.filter (fun r => isP (M - r) ∧ isP (M + r))).card }

theorem murSummationLedger_winner_pos_of_upper_lt_lower
    {M a b_hi : ℕ} (L : MURSummationLedger M a b_hi)
    (h_lt : L.upperCompositeRadii.card < L.lowerPrimeRadii.card) :
    L.goldbachWinnerRadii.Nonempty := by
  have hsum : L.goldbachWinnerRadii.card + L.upperCompositeRadii.card = L.lowerPrimeRadii.card := by
    rw [← Finset.card_union_of_disjoint L.h_disj, L.h_union]
  exact Finset.card_pos.mp (by linarith)

theorem goldbach_pos_of_windowSelection_or_certificate_sum
    {M : ℕ} (hM : 3 ≤ M) (F_win : Finset (Finset ℕ)) (B : Finset ℕ → ℤ)
    (h_adm : ∀ S ∈ F_win, S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M)
    (h_cert : ∀ S ∈ F_win, B S ≤
      ((MURminWindowRules.windowUnobstructedSurvivors M
          (OMC.OMCPairwiseOperations.modularActiveOddStages M) S).card : ℤ)) :
    (∀ C : WindowSelectionCertificate M, ∃ R ∈ C.S, Nat.Prime (M - R) ∧ Nat.Prime (M + R)) ∧
    (1 ≤ (∑ S ∈ F_win, B S) → ∃ S ∈ F_win, ∃ R ∈ S, Nat.Prime (M - R) ∧ Nat.Prime (M + R)) := by
  refine ⟨?_, ?_⟩
  · intro C
    have hwin := MURminWindowRules.fundamental_window_identity_and_certified_selection
      (z := 0) (U_inc := C.U_inc) (L_ov := C.L_ov) (L_z := 0) (U_z := 0) C.J C.S hM
    obtain ⟨R, hRG⟩ := hwin.2.2.1 C.h_inc_le C.h_ov_le C.h_strict_margin
    exact ⟨R, Finset.mem_of_mem_filter R hRG,
      hwin.2.2.2.2.2 C.h_sub_carrier C.h_stages_complete R hRG⟩
  · intro hsum1
    have hex_S : ∃ S ∈ F_win, 1 ≤ B S := by
      by_contra hnone
      push Not at hnone
      have hle0 : (∑ S ∈ F_win, B S) ≤ 0 := by
        calc (∑ S ∈ F_win, B S) ≤ ∑ _S ∈ F_win, (0 : ℤ) :=
              Finset.sum_le_sum fun S hS => Int.le_of_lt_add_one (by simpa using hnone S hS)
          _ = 0 := by simp
      linarith
    obtain ⟨S, hSF, hBS1⟩ := hex_S
    have hG_ge1 : (1 : ℤ) ≤
        ((MURminWindowRules.windowUnobstructedSurvivors M
            (OMC.OMCPairwiseOperations.modularActiveOddStages M) S).card : ℤ) :=
      le_trans hBS1 (h_cert S hSF)
    obtain ⟨R, hRG⟩ := Finset.card_pos.mp (by exact_mod_cast hG_ge1)
    have hwin := MURminWindowRules.fundamental_window_identity_and_certified_selection
      (z := 0) (U_inc := 0) (L_ov := 0) (L_z := 0) (U_z := 0)
      (OMC.OMCPairwiseOperations.modularActiveOddStages M) S hM
    exact ⟨S, hSF, R, Finset.mem_of_mem_filter R hRG,
      hwin.2.2.2.2.2 (h_adm S hSF) Finset.Subset.rfl R hRG⟩

private theorem partAux_pos_diag : ∀ n k : ℕ, n ≤ k → 1 ≤ LimitsAndBounds.PseudoGPFownershipRules.partAux n k
  | 0, _, _ => by rw [LimitsAndBounds.PseudoGPFownershipRules.partAux]
  | n + 1, 0, h => False.elim (Nat.not_succ_le_zero n h)
  | n + 1, k + 1, h => by
    rw [LimitsAndBounds.PseudoGPFownershipRules.partAux]
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with rfl | hlt
    · have hb : Nat.ble n n = true := Nat.ble_self_eq_true n
      rw [hb, ite_eq_left rfl, Nat.sub_self]
      have h0 : LimitsAndBounds.PseudoGPFownershipRules.partAux 0 (n + 1) = 1 := by
        rw [LimitsAndBounds.PseudoGPFownershipRules.partAux]
      rw [h0]; linarith
    · exact le_add_of_le_left (partAux_pos_diag (n + 1) k (Nat.succ_le_of_lt hlt))

private theorem historyMultiplicity_pos_any (n : ℕ) :
    1 ≤ LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity n := by
  unfold LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity
    LimitsAndBounds.PseudoGPFownershipRules.localHistoryCount
    LimitsAndBounds.PseudoGPFownershipRules.partExec
  exact Finset.one_le_prod fun _ _ => partAux_pos_diag _ _ le_rfl

private theorem allExactSpecies14_mem (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) :
    sp ∈ allExactSpecies14 := by
  unfold allExactSpecies14
  cases sp <;> simp

private theorem species_grid_sum {M : ℕ} (S : Finset ℕ) (w : ℕ → ℚ)
    (G_sp : Finset ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
    (hcov : ∀ R ∈ S,
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - R) ∈ G_sp ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + R) ∈ G_sp) :
    murWeightedMass S w =
      ∑ uv ∈ G_sp ×ˢ G_sp, murWeightedMass (murEndpointSpeciesCell M S uv.1 uv.2) w := by
  unfold murWeightedMass murEndpointSpeciesCell
  -- Rewrite filter sum via Finset.sum_filter:
  have hrhs : (∑ uv ∈ G_sp ×ˢ G_sp,
        ∑ x ∈ S.filter (fun R =>
          ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - R) = uv.1 ∧
          ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + R) = uv.2), w x) =
      ∑ x ∈ S, ∑ uv ∈ G_sp ×ˢ G_sp,
        if ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - x) = uv.1 ∧
           ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + x) = uv.2 then w x else 0 := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun R hR => ?_
  obtain ⟨hL, hU⟩ := hcov R hR
  set spL := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M - R)
  set spU := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (M + R)
  rw [Finset.sum_eq_single (spL, spU)]
  · simp
  · intro uv _ hne
    rw [ite_eq_right]
    rintro ⟨e1, e2⟩
    exact hne (Prod.ext e1.symm e2.symm)
  · intro hnot
    exact False.elim (hnot (Finset.mem_product.mpr ⟨hL, hU⟩))

theorem murWeightedMass_speciesMatrix_and_catalan_step2_laws
    {M x : ℕ} (hM : 3 ≤ M) (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (A B_set S N_set : Finset ℕ) (w : ℕ → ℚ) :
    murWeightedMass (A ∪ B_set) w + murWeightedMass (A ∩ B_set) w =
      murWeightedMass A w + murWeightedMass B_set w ∧
    allExactSpecies14.card = 14 ∧
    nonUnitExactSpecies13.card = 13 ∧
    murWeightedMass S w =
      (∑ uv ∈ allExactSpecies14 ×ˢ allExactSpecies14,
        murWeightedMass (murEndpointSpeciesCell M S uv.1 uv.2) w) ∧
    (S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M →
      murWeightedMass S w =
        (∑ uv ∈ nonUnitExactSpecies13 ×ˢ nonUnitExactSpecies13,
          murWeightedMass (murEndpointSpeciesCell M S uv.1 uv.2) w) ∧
      murEndpointSpeciesCell M S .P_A .P_A =
        S.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))) ∧
    pairedCatalanStep2WeightQ x =
      (4 * ((x + 1 : ℕ) : ℚ) * (Topologies.ModularSignatures.chi4Nat x : ℚ)) /
        (((x : ℚ) ^ 2) * (((x + 2 : ℕ) : ℚ) ^ 2)) ∧
    (∀ n ∈ N_set, 2 ≤ n → 1 ≤ LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity n) ∧
    ((∀ n ∈ N_set, 2 ≤ n) →
      (∑ n ∈ N_set,
        (LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity n : ℚ) *
          ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ n) =
        murWeightedMass N_set ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ +
          (∑ n ∈ N_set,
            (LimitsAndBounds.PseudoGPFownershipRules.historySurplus n : ℚ) *
              ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ n)) := by
  -- 1. Weighted inclusion-exclusion:
  have hie : murWeightedMass (A ∪ B_set) w + murWeightedMass (A ∩ B_set) w =
      murWeightedMass A w + murWeightedMass B_set w := by
    unfold murWeightedMass; exact Finset.sum_union_inter
  -- 2. Species cardinalities (zero decidability tactic):
  have hc14 : allExactSpecies14.card = 14 := by
    unfold allExactSpecies14
    repeat rw [Finset.card_insert_of_notMem (by simp)]
    rfl
  have hc13 : nonUnitExactSpecies13.card = 13 := by
    unfold nonUnitExactSpecies13
    have hmem : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14.UNIT ∈ allExactSpecies14 :=
      allExactSpecies14_mem .UNIT
    rw [Finset.card_erase_of_mem hmem, hc14]
  -- 3. 14x14 & 13x13 matrix sums:
  have hmat14 : murWeightedMass S w =
      ∑ uv ∈ allExactSpecies14 ×ˢ allExactSpecies14,
        murWeightedMass (murEndpointSpeciesCell M S uv.1 uv.2) w :=
    species_grid_sum S w allExactSpecies14 fun _ _ => ⟨allExactSpecies14_mem _, allExactSpecies14_mem _⟩
  have hmat13 : S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M →
      murWeightedMass S w =
        (∑ uv ∈ nonUnitExactSpecies13 ×ˢ nonUnitExactSpecies13,
          murWeightedMass (murEndpointSpeciesCell M S uv.1 uv.2) w) ∧
      murEndpointSpeciesCell M S .P_A .P_A =
        S.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R)) := by
    intro hS_sub
    have hbounds : ∀ R ∈ S, 2 ≤ M - R ∧ 2 ≤ M + R := fun R hR => by
      have hRM := hS_sub hR
      have hR_lt : R < M - 2 := Finset.mem_range.mp (Finset.mem_filter.mp hRM).1
      have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
      exact ⟨Nat.le_sub_of_add_le (by linarith), by linarith⟩
    refine ⟨species_grid_sum S w nonUnitExactSpecies13 fun R hR => ?_, ?_⟩
    · obtain ⟨hlo2, hhi2⟩ := hbounds R hR
      exact ⟨Finset.mem_erase.mpr ⟨FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two hlo2,
          allExactSpecies14_mem _⟩,
        Finset.mem_erase.mpr ⟨FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two hhi2,
          allExactSpecies14_mem _⟩⟩
    · unfold murEndpointSpeciesCell
      refine Finset.filter_congr fun R hR => ?_
      obtain ⟨hlo2, hhi2⟩ := hbounds R hR
      rw [FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hlo2,
        FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hhi2]
  -- 4. Paired +2 Catalan identity:
  have hcat2 : pairedCatalanStep2WeightQ x =
      (4 * ((x + 1 : ℕ) : ℚ) * (Topologies.ModularSignatures.chi4Nat x : ℚ)) /
        (((x : ℚ) ^ 2) * (((x + 2 : ℕ) : ℚ) ^ 2)) := by
    have hchi_neg : Topologies.ModularSignatures.chi4Nat (x + 2) =
        -Topologies.ModularSignatures.chi4Nat x := by
      have _ := hx_odd
      unfold Topologies.ModularSignatures.chi4Nat
      have hlt4 : x % 4 < 4 := Nat.mod_lt x (by norm_num)
      rw [Nat.add_mod_right, ← Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 4), Nat.add_mod x 2 4]
      interval_cases x % 4 <;> rfl
    unfold pairedCatalanStep2WeightQ ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ
    rw [hchi_neg, Int.cast_neg]
    have hx_ne : (x : ℚ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
    have hx2_ne : ((x + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by linarith : x + 2 ≠ 0)
    push_cast
    field_simp [hx_ne, hx2_ne]
    ring
  -- 5. Construction-history multiplicity & surplus decomposition:
  have hhist_pos : ∀ n ∈ N_set, 2 ≤ n → 1 ≤ LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity n :=
    fun n _ _ => historyMultiplicity_pos_any n
  have hhist_sum : (∀ n ∈ N_set, 2 ≤ n) →
      (∑ n ∈ N_set,
        (LimitsAndBounds.PseudoGPFownershipRules.historyMultiplicity n : ℚ) *
          ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ n) =
        murWeightedMass N_set ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ +
          (∑ n ∈ N_set,
            (LimitsAndBounds.PseudoGPFownershipRules.historySurplus n : ℚ) *
              ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ n) := by
    intro _
    unfold murWeightedMass LimitsAndBounds.PseudoGPFownershipRules.historySurplus
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hm1 := historyMultiplicity_pos_any n
    rw [Nat.cast_sub hm1, Nat.cast_one]
    ring
  exact ⟨hie, hc14, hc13, hmat14, hmat13, hcat2, hhist_pos, hhist_sum⟩

private theorem striker_hit_prime_or_composite {M z : ℕ}
    (hz7 : 7 ≤ z) (hz2M : z ≤ 2 * M) (hz_cop6 : Nat.Coprime z 6) :
    (Nat.Prime z → endpointStrikerHitCount M z = (if 1 ≤ endpointStrikerHitCount M z then 1 else 0)) ∧
    (¬ Nat.Prime z → 1 ≤ endpointStrikerHitCount M z) := by
  refine ⟨?_, ?_⟩
  · intro hpz
    have hle1 : endpointStrikerHitCount M z ≤ 1 := by
      unfold endpointStrikerHitCount
      refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
      obtain ⟨h1_act, hd1⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨h2_act, hd2⟩ := Finset.mem_filter.mp hq₂
      have hp1 : Nat.Prime q₁ := (Finset.mem_filter.mp h1_act).2
      have hp2 : Nat.Prime q₂ := (Finset.mem_filter.mp h2_act).2
      have e1 : q₁ = z := (Nat.prime_dvd_prime_iff_eq hp1 hpz).mp hd1
      have e2 : q₂ = z := (Nat.prime_dvd_prime_iff_eq hp2 hpz).mp hd2
      exact e1.trans e2.symm
    rcases eq_or_lt_of_le (Nat.zero_le (endpointStrikerHitCount M z)) with hz0 | hpos
    · rw [← hz0]; simp
    · have he1 : endpointStrikerHitCount M z = 1 := le_antisymm hle1 (Nat.succ_le_of_lt hpos)
      rw [he1]; simp
  · intro hnpz
    set d := z.minFac
    have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
    have hd_dvd : d ∣ z := Nat.minFac_dvd z
    have hd_ne2 : d ≠ 2 := fun h2 => by
      have hd6 : d ∣ 6 := by rw [h2]; norm_num
      exact hd_pr.not_dvd_one (hz_cop6.gcd_eq_one ▸ Nat.dvd_gcd hd_dvd hd6)
    have hd_ne3 : d ≠ 3 := fun h3 => by
      have hd6 : d ∣ 6 := by rw [h3]; norm_num
      exact hd_pr.not_dvd_one (hz_cop6.gcd_eq_one ▸ Nat.dvd_gcd hd_dvd hd6)
    have hd5 : 5 ≤ d := by
      have hd2 := hd_pr.two_le
      by_contra hlt5
      interval_cases d
      · exact hd_ne2 rfl
      · exact hd_ne3 rfl
      · exact absurd hd_pr (by norm_num)
    obtain ⟨_, hd_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec (by linarith) hnpz
    have hd_le : d ≤ Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) := by
      apply hd_sq.trans
      rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
        Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
      exact Nat.sqrt_le_sqrt hz2M
    unfold endpointStrikerHitCount activeOddStrikersGe5
    exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd5, hd_le⟩, hd_pr⟩, hd_dvd⟩⟩

theorem fiveTerm_and_twoTier_mur_ledger_conservation
    {M : ℕ} (hM : 7 ≤ M) (L_in : FiveTermMURLedger M) :
    (∃ L : FiveTermMURLedger M,
      L.A_ge7 = (murAdmissibleRadiiGe7 M).card ∧
      L.G_ge7 = ((murAdmissibleRadiiGe7 M).filter (fun r =>
        (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card ∧
      L.I_bilateral + L.P_self + L.R_intra = L.I_div ∧
      L.G_ge7 + L.I_bilateral = L.A_ge7 + L.R_bilateral ∧
      L.G_ge7 + L.I_div = L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral) ∧
    (L_in.G_ge7 + L_in.I_div = L_in.A_ge7 + L_in.P_self + L_in.R_intra + L_in.R_bilateral →
      L_in.I_div < L_in.A_ge7 + L_in.P_self + L_in.R_intra + L_in.R_bilateral →
      1 ≤ L_in.G_ge7) := by
  set L := mkFiveTermMURLedger M
  have htier1 : L.I_bilateral + L.P_self + L.R_intra = L.I_div := by
    dsimp only [L, mkFiveTermMURLedger]
    set R := murAdmissibleRadiiGe7 M
    set isP := fun z => z ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
    set dOf := endpointStrikerHitCount M
    have hrail_id : ∀ f : ℕ → ℕ,
        (∀ r ∈ R, 7 ≤ f r ∧ f r ≤ 2 * M ∧ Nat.Coprime (f r) 6) →
        (R.filter (fun r => ¬ isP (f r))).card +
          (R.filter (fun r => isP (f r) ∧ 1 ≤ dOf (f r))).card +
          (∑ r ∈ R.filter (fun r => ¬ isP (f r)), (dOf (f r) - 1)) =
        ∑ r ∈ R, dOf (f r) := by
      intro f hf
      have hdisj : Disjoint (R.filter (fun r => isP (f r))) (R.filter (fun r => ¬ isP (f r))) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : R.filter (fun r => isP (f r)) ∪ R.filter (fun r => ¬ isP (f r)) = R := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun hr => (em (isP (f r))).elim (fun hp => Or.inl ⟨hr, hp⟩) (fun hnp => Or.inr ⟨hr, hnp⟩)⟩
      have hrhs_split : ∑ r ∈ R, dOf (f r) =
          (∑ r ∈ R.filter (fun r => isP (f r)), dOf (f r)) +
            (∑ r ∈ R.filter (fun r => ¬ isP (f r)), dOf (f r)) := by
        conv_lhs => rw [← hunion]
        exact Finset.sum_union hdisj
      have hpr_sum : (∑ r ∈ R.filter (fun r => isP (f r)), dOf (f r)) =
          (R.filter (fun r => isP (f r) ∧ 1 ≤ dOf (f r))).card := by
        have hcongr : (∑ r ∈ R.filter (fun r => isP (f r)), dOf (f r)) =
            ∑ r ∈ R.filter (fun r => isP (f r)), if 1 ≤ dOf (f r) then 1 else 0 :=
          Finset.sum_congr rfl fun r hr => by
            obtain ⟨hrR, hpf⟩ := Finset.mem_filter.mp hr
            obtain ⟨h7, h2M, hc6⟩ := hf r hrR
            exact (striker_hit_prime_or_composite h7 h2M hc6).1 hpf
        rw [hcongr, ← Finset.card_filter]
        congr 1; ext r; simp [Finset.mem_filter, and_assoc]
      have hcomp_sum : (∑ r ∈ R.filter (fun r => ¬ isP (f r)), dOf (f r)) =
          (R.filter (fun r => ¬ isP (f r))).card +
            ∑ r ∈ R.filter (fun r => ¬ isP (f r)), (dOf (f r) - 1) := by
        have hcongr : (∑ r ∈ R.filter (fun r => ¬ isP (f r)), dOf (f r)) =
            ∑ r ∈ R.filter (fun r => ¬ isP (f r)), (1 + (dOf (f r) - 1)) :=
          Finset.sum_congr rfl fun r hr => by
            obtain ⟨hrR, hnpf⟩ := Finset.mem_filter.mp hr
            obtain ⟨h7, h2M, hc6⟩ := hf r hrR
            have hd1 := (striker_hit_prime_or_composite h7 h2M hc6).2 hnpf
            exact (Nat.add_sub_of_le hd1).symm
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hrhs_split, hpr_sum, hcomp_sum]; ring
    have hlo_b : ∀ r ∈ R, 7 ≤ M - r ∧ M - r ≤ 2 * M ∧ Nat.Coprime (M - r) 6 := fun r hr => by
      obtain ⟨hr_rng, hc_lo, _⟩ := Finset.mem_filter.mp hr
      have hr_lt : r < M - 6 := Finset.mem_range.mp hr_rng
      have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
      exact ⟨Nat.le_sub_of_add_le (by linarith), (Nat.sub_le M r).trans (by linarith), hc_lo⟩
    have hhi_b : ∀ r ∈ R, 7 ≤ M + r ∧ M + r ≤ 2 * M ∧ Nat.Coprime (M + r) 6 := fun r hr => by
      obtain ⟨hr_rng, _, hc_hi⟩ := Finset.mem_filter.mp hr
      have hr_lt : r < M - 6 := Finset.mem_range.mp hr_rng
      have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
      exact ⟨by linarith, by linarith, hc_hi⟩
    have e_lo := hrail_id (fun r => M - r) hlo_b
    have e_hi := hrail_id (fun r => M + r) hhi_b
    rw [Finset.sum_add_distrib]
    linarith
  have htier2 : L.G_ge7 + L.I_bilateral = L.A_ge7 + L.R_bilateral := by
    dsimp only [L, mkFiveTermMURLedger]
    set R := murAdmissibleRadiiGe7 M
    have hbounds : ∀ r ∈ R, 2 ≤ M - r ∧ 2 ≤ M + r := fun r hr => by
      have hr_lt : r < M - 6 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
      exact ⟨Nat.le_sub_of_add_le (by linarith), by linarith⟩
    have hsum_pt : ∑ r ∈ R,
        (OMC.OMCBitwiseOperations.primeBit (M - r) * OMC.OMCBitwiseOperations.primeBit (M + r) +
          OMC.OMCBitwiseOperations.compBit (M - r) + OMC.OMCBitwiseOperations.compBit (M + r)) =
        ∑ r ∈ R, (1 + OMC.OMCBitwiseOperations.compBit (M - r) * OMC.OMCBitwiseOperations.compBit (M + r)) :=
      Finset.sum_congr rfl fun r hr =>
        OMC.OMCBitwiseOperations.bilateral_pointwise_four_cell_identity (hbounds r hr).1 (hbounds r hr).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one] at hsum_pt
    have hG : (∑ r ∈ R, OMC.OMCBitwiseOperations.primeBit (M - r) * OMC.OMCBitwiseOperations.primeBit (M + r)) =
        (R.filter (fun r =>
          (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold OMC.OMCBitwiseOperations.primeBit
      by_cases h1 : (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier <;>
        by_cases h2 : (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier <;>
        simp [h1, h2]
    have hClo : (∑ r ∈ R, OMC.OMCBitwiseOperations.compBit (M - r)) =
        (R.filter (fun r => ¬ (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      unfold OMC.OMCBitwiseOperations.compBit LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite
      simp [(hbounds r hr).1]
    have hChi : (∑ r ∈ R, OMC.OMCBitwiseOperations.compBit (M + r)) =
        (R.filter (fun r => ¬ (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      unfold OMC.OMCBitwiseOperations.compBit LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite
      simp [(hbounds r hr).2]
    have hCC : (∑ r ∈ R, OMC.OMCBitwiseOperations.compBit (M - r) * OMC.OMCBitwiseOperations.compBit (M + r)) =
        (R.filter (fun r =>
          ¬ (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
          ¬ (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      unfold OMC.OMCBitwiseOperations.compBit LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite
      have h1 := (hbounds r hr).1
      have h2 := (hbounds r hr).2
      by_cases p1 : (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier <;>
        by_cases p2 : (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier <;>
        simp [h1, h2, p1, p2]
    rw [hG, hClo, hChi, hCC] at hsum_pt
    linarith
  exact ⟨⟨L, rfl, rfl, htier1, htier2, by linarith⟩, fun h1 h2 => by linarith⟩

theorem bilateralFTDM_speciesMatrix_and_catalan_conservation
    {A W M : ℕ} (hW : 0 < W) (hM : 3 ≤ M)
    (S : Finset ℕ) (hS : S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M)
    (spL spU : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) :
    let C := OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW S
    murEndpointSpeciesCell M S spL spU =
      S.filter (fun R => (C.loSample R).species14 = spL ∧ (C.hiSample R).species14 = spU) ∧
    murEndpointSpeciesCell M S .P_A .P_A =
      MURWaveSymmetricSumRules.murWitnessRadii M ∩ S ∧
    (∀ R ∈ S,
      (C.loSample R).catalanWeightQ * (C.hiSample R).catalanWeightQ =
        ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M - R) *
        ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M + R)) := by
  dsimp only [OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier,
    FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet]
  have hbounds : ∀ R ∈ S, 1 ≤ M - R ∧ 1 ≤ M + R := fun R hR => by
    have hR_lt : R < M - 2 := Finset.mem_range.mp (Finset.mem_filter.mp (hS hR)).1
    have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
    exact ⟨Nat.le_sub_of_add_le (by linarith), by linarith⟩
  have hsp_eq : ∀ n : ℕ, 1 ≤ n →
      (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A n).species14 =
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n := fun n hn1 => by
    dsimp only [FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample,
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf]
    rw [(FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn1).1]
  refine ⟨?_, ?_, ?_⟩
  · unfold murEndpointSpeciesCell
    refine Finset.filter_congr fun R hR => ?_
    rw [hsp_eq (M - R) (hbounds R hR).1, hsp_eq (M + R) (hbounds R hR).2]
  · have hpa := ((murWeightedMass_speciesMatrix_and_catalan_step2_laws
      (x := 1) hM le_rfl rfl ∅ ∅ S ∅ (fun _ => 0)).2.2.2.2.1 hS).2
    rw [hpa]
    ext R
    simp only [MURWaveSymmetricSumRules.murWitnessRadii, Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨hRS, hp⟩ => ⟨⟨hS hRS, hp⟩, hRS⟩, fun ⟨⟨_, hp⟩, hRS⟩ => ⟨hRS, hp⟩⟩
  · intro _ _; rfl

end

end ExactFlickerTheorem.Operations.MUR.MURsummation
