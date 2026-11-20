module

public import Operations.OMC.OMCBitwiseOperations
public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.OMCPairwiseOperations

@[expose] public section

/-- Exact 4-Cell Bilateral OMC Ledger over an admissible radius Finset `R_adm ⊆ [1, M - 3]`. -/
structure OMCPairwiseLedger (M : ℕ) (R_adm : Finset ℕ) where
  N_PP : ℕ
  T_lo : ℕ
  T_hi : ℕ
  N_CC : ℕ

/-- **Adapter B (`K07-002` + `V8.2`) `QRCoordinate`-Zero Paired-Stage Sets on `midpointOddRadiusFinset M`:** -/
def omcProperPairedAt (M p R : ℕ) : Prop :=
  ((Topologies.ModularTopologies.qrEncode (M - R) p).2 = 0 ∧ p < M - R) ∨
  ((Topologies.ModularTopologies.qrEncode (M + R) p).2 = 0 ∧ p < M + R)

instance instDecidableOmcProperPairedAt (M p R : ℕ) : Decidable (omcProperPairedAt M p R) :=
  inferInstanceAs (Decidable (
    ((Topologies.ModularTopologies.qrEncode (M - R) p).2 = 0 ∧ p < M - R) ∨
    ((Topologies.ModularTopologies.qrEncode (M + R) p).2 = 0 ∧ p < M + R)))

def modularActiveOddStages (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime

def modularRawHitsOdd (M p : ℕ) : Finset ℕ :=
  (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter (fun R =>
    (Topologies.ModularTopologies.qrEncode (M - R) p).2 = 0 ∨
    (Topologies.ModularTopologies.qrEncode (M + R) p).2 = 0)

def modularStrictHitsOdd (M p : ℕ) : Finset ℕ :=
  (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter (fun R => omcProperPairedAt M p R)

def modularBeforeOdd (M p : ℕ) : Finset ℕ :=
  (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter (fun R =>
    ∀ q ∈ modularActiveOddStages M, q < p → ¬ omcProperPairedAt M q R)

def modularNewHitsOdd (M p : ℕ) : Finset ℕ := modularBeforeOdd M p ∩ modularStrictHitsOdd M p
def modularPriorHitsOdd (M p : ℕ) : Finset ℕ := modularStrictHitsOdd M p \ modularBeforeOdd M p
def modularEndpointCorrectionOdd (M p : ℕ) : Finset ℕ := modularRawHitsOdd M p \ modularStrictHitsOdd M p

/-- **Canonical Obstructed Endpoint & `V8.2` Same-Endpoint vs. Cross-Endpoint Prior-Overlap Split:** -/
def canonicalObstructedEndpoint (M p R : ℕ) : ℕ :=
  if (Topologies.ModularTopologies.qrEncode (M - R) p).2 = 0 ∧ p < M - R then M - R else M + R

def modularSameEndpointPriorHits (M p : ℕ) : Finset ℕ :=
  (modularPriorHitsOdd M p).filter (fun R => (canonicalObstructedEndpoint M p R).minFac < p)

def modularCrossEndpointPriorHits (M p : ℕ) : Finset ℕ :=
  (modularPriorHitsOdd M p).filter (fun R => (canonicalObstructedEndpoint M p R).minFac = p)

/-- **Pure-`ℤ` Integer-Scaled Stage Signed Discrepancy, Raw Signed Error, Pure-`ℚ` Potential Telescope & CRT Orbit Phase Error:** -/
def stageSignedDiscrepancyInt (M p : ℕ) : ℤ :=
  (p : ℤ) * ((modularNewHitsOdd M p).card : ℤ) -
    (OMCsubgroupDefinitions.pairedRayClassCount p (2 * M) : ℤ) * ((modularBeforeOdd M p).card : ℤ)

def stageRawSignedErrorInt (M p : ℕ) : ℤ :=
  (p : ℤ) * ((modularRawHitsOdd M p).card : ℤ) -
    (OMCsubgroupDefinitions.pairedRayClassCount p (2 * M) : ℤ) * ((modularBeforeOdd M p).card : ℤ)

def stageIdealSurvivalRateQ (M p : ℕ) : ℚ :=
  1 - (OMCsubgroupDefinitions.pairedRayClassCount p (2 * M) : ℚ) / (p : ℚ)

def idealPhysicalMassQ (M : ℕ) : ℚ :=
  ((LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).card : ℚ) *
    ∏ p ∈ modularActiveOddStages M, stageIdealSurvivalRateQ M p

def stageDiscrepancyWeightQ (M p : ℕ) : ℚ :=
  (1 / (p : ℚ)) * ∏ q ∈ (modularActiveOddStages M).filter (p < ·), stageIdealSurvivalRateQ M q

def cumulativeSignedDiscrepancyQ (M : ℕ) : ℚ :=
  ∑ p ∈ modularActiveOddStages M,
    stageDiscrepancyWeightQ M p * (stageSignedDiscrepancyInt M p : ℚ)

def translatedPhaseHits (S : Finset ℕ) (M p a : ℕ) : Finset ℕ :=
  S.filter (fun R => (R + a) % p = M % p ∨ (R + a) % p = (p - M % p) % p)

def translatedPhaseErrorInt (S : Finset ℕ) (M p a : ℕ) : ℤ :=
  (p : ℤ) * ((translatedPhaseHits S M p a).card : ℤ) -
    (OMCsubgroupDefinitions.pairedRayClassCount p (2 * M) : ℤ) * (S.card : ℤ)

/-- **Higher-Order Bonferroni Intersection Moments `S_j`, Truncations `T_r`, & 5th-Order Defect `D_5` (`Composite-Modulus CRT` §§10–12):** -/
def familyIntersectionMoment (S I : Finset ℕ) (A : ℕ → Finset ℕ) (j : ℕ) : ℕ :=
  ∑ x ∈ S, Nat.choose ((I.filter (fun i => x ∈ A i)).card) j

def bonferroniTruncation (S I : Finset ℕ) (A : ℕ → Finset ℕ) (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 r, ((-1 : ℤ) ^ (j + 1)) * (familyIntersectionMoment S I A j : ℤ)

def bonferroniFourthDefect (S I : Finset ℕ) (A : ℕ → Finset ℕ) : ℕ :=
  ∑ x ∈ I.biUnion (fun i => S ∩ A i), Nat.choose ((I.filter (fun i => x ∈ A i)).card - 1) 4

def bonferroniFifthDefect (S I : Finset ℕ) (A : ℕ → Finset ℕ) : ℕ :=
  ∑ x ∈ I.biUnion (fun i => S ∩ A i), Nat.choose ((I.filter (fun i => x ∈ A i)).card - 1) 5

private def prefixSurvAt (M n : ℕ) : Finset ℕ :=
  (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun R => ∀ q ∈ modularActiveOddStages M, q ≤ n → ¬ omcProperPairedAt M q R)

private def prefixPotentialAtQ (M n : ℕ) : ℚ :=
  ((prefixSurvAt M n).card : ℚ) *
    ∏ q ∈ (modularActiveOddStages M).filter (n < ·), stageIdealSurvivalRateQ M q

attribute [local instance 10] Classical.propDecidable

theorem m64_stage_coset_quotient_shear_conservation
    {M : ℕ} (A_s : Finset ℕ) (h_bounds : ∀ r ∈ A_s, 1 ≤ r ∧ r ≤ M - 2) :
    let N_PP := (A_s.filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))).card
    let T_lo := (A_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r))).card
    let T_hi := (A_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card
    let J_both := (A_s.filter (fun r =>
      LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r) ∧
      LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card
    N_PP + T_lo + T_hi = A_s.card + J_both := by
  dsimp only
  have hsum_pt : ∑ r ∈ A_s,
      (OMCBitwiseOperations.primeBit (M - r) * OMCBitwiseOperations.primeBit (M + r) +
        OMCBitwiseOperations.compBit (M - r) + OMCBitwiseOperations.compBit (M + r)) =
      ∑ r ∈ A_s, (1 + OMCBitwiseOperations.compBit (M - r) * OMCBitwiseOperations.compBit (M + r)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr1, hrM⟩ := h_bounds r hr
    have hM2 : 2 ≤ M := by
      rcases M with _ | _ | m
      · change r ≤ 0 at hrM; linarith
      · change r ≤ 0 at hrM; linarith
      · exact Nat.le_add_left 2 m
    have hlo2 : 2 ≤ M - r := by
      have := Nat.sub_add_cancel hM2
      exact Nat.le_sub_of_add_le (by linarith)
    exact OMCBitwiseOperations.bilateral_pointwise_four_cell_identity hlo2 (by linarith)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum_pt
  have hpp : (∑ r ∈ A_s, OMCBitwiseOperations.primeBit (M - r) * OMCBitwiseOperations.primeBit (M + r)) =
      (A_s.filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold OMCBitwiseOperations.primeBit PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
    by_cases h1 : Nat.Prime (M - r) <;> by_cases h2 : Nat.Prime (M + r) <;> simp [h1, h2]
  have htlo : (∑ r ∈ A_s, OMCBitwiseOperations.compBit (M - r)) =
      (A_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r))).card := by
    rw [Finset.card_filter]; rfl
  have hthi : (∑ r ∈ A_s, OMCBitwiseOperations.compBit (M + r)) =
      (A_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card := by
    rw [Finset.card_filter]; rfl
  have hjcc : (∑ r ∈ A_s, OMCBitwiseOperations.compBit (M - r) * OMCBitwiseOperations.compBit (M + r)) =
      (A_s.filter (fun r =>
        LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r) ∧
        LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold OMCBitwiseOperations.compBit
    by_cases h1 : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r) <;>
      by_cases h2 : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r) <;> simp [h1, h2]
  rwa [hpp, htlo, hthi, hjcc] at hsum_pt

theorem mkOMCPairwiseLedger_conservation {M : ℕ} (R_adm : Finset ℕ)
    (h_bounds : ∀ r ∈ R_adm, 1 ≤ r ∧ r ≤ M - 2) :
    ∃ L : OMCPairwiseLedger M R_adm,
      L.N_PP = (R_adm.filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))).card ∧
      L.N_PP + L.T_lo + L.T_hi = R_adm.card + L.N_CC := by
  refine ⟨{
    N_PP := (R_adm.filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))).card
    T_lo := (R_adm.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r))).card
    T_hi := (R_adm.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card
    N_CC := (R_adm.filter (fun r =>
      LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M - r) ∧
      LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card
  }, rfl, m64_stage_coset_quotient_shear_conservation R_adm h_bounds⟩

theorem goldbach_pos_of_strict_omc_margin {M : ℕ} {R_adm : Finset ℕ}
    (L : OMCPairwiseLedger M R_adm)
    (h_con : L.N_PP + L.T_lo + L.T_hi = R_adm.card + L.N_CC)
    (h_margin : L.T_lo + L.T_hi < R_adm.card + L.N_CC) :
    1 ≤ L.N_PP := by
  linarith

private theorem mem_midpointOddRadiusFinset_endpoints {M R : ℕ} (hM : 3 ≤ M)
    (hR : R ∈ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M) :
    3 ≤ M - R ∧ (M - R) % 2 = 1 ∧ 3 ≤ M + R ∧ M + R ≤ 2 * M - 3 ∧ (M + R) % 2 = 1 := by
  obtain ⟨hR_rng, hodd_lo⟩ := Finset.mem_filter.mp hR
  have hR_lt : R < M - 2 := Finset.mem_range.mp hR_rng
  have hM2_sub : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
  have hMR3 : 3 ≤ M - R := Nat.le_sub_of_add_le (by linarith)
  have hMR_hi : M + R ≤ 2 * M - 3 := Nat.le_sub_of_add_le (by linarith)
  have hsum : (M - R) + 2 * R = M + R := by
    have := Nat.sub_add_cancel (by linarith : R ≤ M); linarith
  have hodd_hi : (M + R) % 2 = 1 := by
    rw [← hsum, Nat.add_mul_mod_self_left, hodd_lo]
  exact ⟨hMR3, hodd_lo, by linarith, hMR_hi, hodd_hi⟩

private theorem modularPrior_split_same_cross {M p : ℕ}
    (hp : p ∈ modularActiveOddStages M) :
    Disjoint (modularSameEndpointPriorHits M p) (modularCrossEndpointPriorHits M p) ∧
    (modularPriorHitsOdd M p).card =
      (modularSameEndpointPriorHits M p).card + (modularCrossEndpointPriorHits M p).card ∧
    (modularRawHitsOdd M p).card =
      (modularNewHitsOdd M p).card + (modularSameEndpointPriorHits M p).card +
        (modularCrossEndpointPriorHits M p).card + (modularEndpointCorrectionOdd M p).card := by
  obtain ⟨_, hp_pr⟩ := Finset.mem_filter.mp hp
  have hdisj : Disjoint (modularSameEndpointPriorHits M p) (modularCrossEndpointPriorHits M p) :=
    Finset.disjoint_filter.mpr fun _ _ hlt heq => by linarith
  have hunion_prior : modularSameEndpointPriorHits M p ∪ modularCrossEndpointPriorHits M p =
      modularPriorHitsOdd M p := by
    ext R
    simp only [modularSameEndpointPriorHits, modularCrossEndpointPriorHits, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hprior => ?_⟩
    have hstrict := (Finset.mem_sdiff.mp hprior).1
    have hprop := (Finset.mem_filter.mp hstrict).2
    have hmin_le : (canonicalObstructedEndpoint M p R).minFac ≤ p := by
      unfold canonicalObstructedEndpoint
      split_ifs with hlo
      · exact Nat.minFac_le_of_dvd hp_pr.two_le (Nat.dvd_of_mod_eq_zero hlo.1)
      · have hhi := hprop.resolve_left hlo
        exact Nat.minFac_le_of_dvd hp_pr.two_le (Nat.dvd_of_mod_eq_zero hhi.1)
    exact (lt_or_eq_of_le hmin_le).elim (fun hlt => Or.inl ⟨hprior, hlt⟩) (fun heq => Or.inr ⟨hprior, heq⟩)
  have hprior_card : (modularPriorHitsOdd M p).card =
      (modularSameEndpointPriorHits M p).card + (modularCrossEndpointPriorHits M p).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion_prior]
  have hsub_raw : modularStrictHitsOdd M p ⊆ modularRawHitsOdd M p := fun R hR => by
    obtain ⟨hRM, hprop⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨hRM, hprop.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  have hraw_split : (modularRawHitsOdd M p).card =
      (modularStrictHitsOdd M p).card + (modularEndpointCorrectionOdd M p).card := by
    unfold modularEndpointCorrectionOdd
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_raw]
  have hstrict_split : (modularStrictHitsOdd M p).card =
      (modularNewHitsOdd M p).card + (modularPriorHitsOdd M p).card := by
    unfold modularNewHitsOdd modularPriorHitsOdd
    have hd : Disjoint (modularBeforeOdd M p ∩ modularStrictHitsOdd M p)
        (modularStrictHitsOdd M p \ modularBeforeOdd M p) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu : (modularBeforeOdd M p ∩ modularStrictHitsOdd M p) ∪
        (modularStrictHitsOdd M p \ modularBeforeOdd M p) = modularStrictHitsOdd M p := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => h.elim And.right And.left,
        fun hx => (em (x ∈ modularBeforeOdd M p)).elim (fun hb => Or.inl ⟨hb, hx⟩) (fun hnb => Or.inr ⟨hx, hnb⟩)⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  exact ⟨hdisj, hprior_card, by linarith⟩

private theorem blocked_partition_by_newHits {M : ℕ} (hM : 3 ≤ M) :
    let R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
    let G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
    (R_M \ G_M).card = ∑ q ∈ modularActiveOddStages M, (modularNewHitsOdd M q).card := by
  dsimp only
  set R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
  set P_M := modularActiveOddStages M
  set G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
  set B_M := R_M \ G_M
  have hdisj : (P_M : Set ℕ).PairwiseDisjoint (modularNewHitsOdd M) := fun q₁ hq₁ q₂ hq₂ hne => by
    change Disjoint (modularNewHitsOdd M q₁) (modularNewHitsOdd M q₂); rw [Finset.disjoint_left]
    intro R h1 h2; obtain ⟨hb1, hs1⟩ := Finset.mem_inter.mp h1; obtain ⟨hb2, hs2⟩ := Finset.mem_inter.mp h2
    exact (lt_or_gt_of_ne hne).elim (fun hlt => (Finset.mem_filter.mp hb2).2 q₁ hq₁ hlt (Finset.mem_filter.mp hs1).2)
      (fun hgt => (Finset.mem_filter.mp hb1).2 q₂ hq₂ hgt (Finset.mem_filter.mp hs2).2)
  have hbiu : P_M.biUnion (modularNewHitsOdd M) = B_M := by
    ext R; simp only [Finset.mem_biUnion, B_M, G_M, Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq_in, hR_new⟩
      have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq_in).2
      obtain ⟨hRM, hprop⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hR_new).2
      refine ⟨hRM, fun ⟨_, hp_lo, hp_hi⟩ => ?_⟩
      rcases hprop with ⟨hmod, hlt⟩ | ⟨hmod, hlt⟩
      · rcases hp_lo.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | hself <;> linarith [hq_pr.two_le]
      · rcases hp_hi.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | hself <;> linarith [hq_pr.two_le]
    · rintro ⟨hRM, hnotG⟩
      have hnp : ¬ (Nat.Prime (M - R) ∧ Nat.Prime (M + R)) := fun hp => hnotG ⟨hRM, hp⟩
      obtain ⟨hlo3, hlo_odd, hhi3, hhi_le, hhi_odd⟩ := mem_midpointOddRadiusFinset_endpoints hM hRM
      have hex_hit : (P_M.filter (fun q => omcProperPairedAt M q R)).Nonempty := by
        have hcomp_endpoint : ∀ x : ℕ, 3 ≤ x → x ≤ 2 * M → x % 2 = 1 → ¬ Nat.Prime x →
            x.minFac ∈ P_M ∧ (Topologies.ModularTopologies.qrEncode x x.minFac).2 = 0 ∧ x.minFac < x :=
          fun x hx3 hx2M hx_odd hx_np => by
            have hm_pr : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
            have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
            have hm_ne2 : x.minFac ≠ 2 := fun h2 => by linarith [Nat.mod_eq_zero_of_dvd (h2 ▸ hm_dvd)]
            obtain ⟨_, hm_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec (by linarith) hx_np
            have hm_le : x.minFac ≤ Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) := hm_sq.trans (by
              rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt, Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
              exact Nat.sqrt_le_sqrt hx2M)
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_ne hm_pr.two_le hm_ne2.symm), hm_le⟩, hm_pr⟩,
              Nat.mod_eq_zero_of_dvd hm_dvd, lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hx_np (heq ▸ hm_pr)⟩
        by_cases hplo : Nat.Prime (M - R)
        · obtain ⟨hmem, hmod, hlt⟩ := hcomp_endpoint (M + R) hhi3 (hhi_le.trans (Nat.sub_le _ _)) hhi_odd (fun hphi => hnp ⟨hplo, hphi⟩)
          exact ⟨(M + R).minFac, Finset.mem_filter.mpr ⟨hmem, Or.inr ⟨hmod, hlt⟩⟩⟩
        · obtain ⟨hmem, hmod, hlt⟩ := hcomp_endpoint (M - R) hlo3 ((Nat.sub_le M R).trans (by linarith)) hlo_odd hplo
          exact ⟨(M - R).minFac, Finset.mem_filter.mpr ⟨hmem, Or.inl ⟨hmod, hlt⟩⟩⟩
      set S_hit := P_M.filter (fun q => omcProperPairedAt M q R); set q₀ := S_hit.min' hex_hit
      obtain ⟨hq₀_in, hq₀_prop⟩ := Finset.mem_filter.mp (Finset.min'_mem S_hit hex_hit)
      exact ⟨q₀, hq₀_in, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hRM, fun q hq_in hlt_q₀ hprop_q =>
        not_le_of_gt hlt_q₀ (Finset.min'_le S_hit q (Finset.mem_filter.mpr ⟨hq_in, hprop_q⟩))⟩,
        Finset.mem_filter.mpr ⟨hRM, hq₀_prop⟩⟩⟩
  rw [← hbiu, Finset.card_biUnion hdisj]

theorem adapterB_unitModular_four_part_mur_conservation
    {M p : ℕ} (hM : 3 ≤ M) (hp : p ∈ modularActiveOddStages M) :
    let R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
    let P_M := modularActiveOddStages M
    let G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
    let B_M := R_M \ G_M
    Disjoint (modularSameEndpointPriorHits M p) (modularCrossEndpointPriorHits M p) ∧
    (modularRawHitsOdd M p).card =
      (modularNewHitsOdd M p).card +
      (modularSameEndpointPriorHits M p).card +
      (modularCrossEndpointPriorHits M p).card +
      (modularEndpointCorrectionOdd M p).card ∧
    B_M.card = (∑ q ∈ P_M, (modularNewHitsOdd M q).card) ∧
    G_M.card + (∑ q ∈ P_M, (modularRawHitsOdd M q).card) =
      R_M.card +
      (∑ q ∈ P_M, (modularSameEndpointPriorHits M q).card) +
      (∑ q ∈ P_M, (modularCrossEndpointPriorHits M q).card) +
      (∑ q ∈ P_M, (modularEndpointCorrectionOdd M q).card) := by
  dsimp only
  obtain ⟨hdisj_p, _, hraw_p⟩ := modularPrior_split_same_cross hp
  have hB_card := blocked_partition_by_newHits hM
  set R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
  set P_M := modularActiveOddStages M
  set G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
  have hGB_card : G_M.card + (R_M \ G_M).card = R_M.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hsum_raw : (∑ q ∈ P_M, (modularRawHitsOdd M q).card) =
      (∑ q ∈ P_M, (modularNewHitsOdd M q).card) +
      (∑ q ∈ P_M, (modularSameEndpointPriorHits M q).card) +
      (∑ q ∈ P_M, (modularCrossEndpointPriorHits M q).card) +
      (∑ q ∈ P_M, (modularEndpointCorrectionOdd M q).card) := by
    calc (∑ q ∈ P_M, (modularRawHitsOdd M q).card)
        = ∑ q ∈ P_M, ((modularNewHitsOdd M q).card + (modularSameEndpointPriorHits M q).card +
            (modularCrossEndpointPriorHits M q).card + (modularEndpointCorrectionOdd M q).card) :=
          Finset.sum_congr rfl fun q hq => (modularPrior_split_same_cross hq).2.2
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine ⟨hdisj_p, hraw_p, hB_card, ?_⟩
  linarith

private theorem bonferroniTruncation_eq_sum_site (S I : Finset ℕ) (A : ℕ → Finset ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) :
    bonferroniTruncation S I A r =
      ∑ x ∈ I.biUnion (fun i => S ∩ A i),
        OMCBitwiseOperations.bonferroniTruncWeight r ((I.filter (fun i => x ∈ A i)).card) := by
  unfold bonferroniTruncation familyIntersectionMoment OMCBitwiseOperations.bonferroniTruncWeight
  have hswap : (∑ j ∈ Finset.Icc 1 r, (-1 : ℤ) ^ (j + 1) *
        ((∑ x ∈ S, Nat.choose (I.filter (fun i => x ∈ A i)).card j : ℕ) : ℤ)) =
      ∑ x ∈ S, ∑ j ∈ Finset.Icc 1 r, (-1 : ℤ) ^ (j + 1) *
        (Nat.choose (I.filter (fun i => x ∈ A i)).card j : ℤ) := by
    simp only [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  set B := I.biUnion (fun i => S ∩ A i)
  have hB_sub : B ⊆ S := fun x hx => by
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxi).1
  symm
  refine Finset.sum_subset hB_sub fun x hxS hnotB => ?_
  have hk0 : (I.filter (fun i => x ∈ A i)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hiI, hxA⟩ := Finset.mem_filter.mp hi
    exact hnotB (Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_inter.mpr ⟨hxS, hxA⟩⟩)
  have _ := hr1
  rw [hk0]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [Nat.choose_eq_zero_of_lt (by linarith : 0 < j)]; simp

private theorem prod_primes_ge_pow {T : Finset ℕ} {b : ℕ}
    (hge : ∀ q ∈ T, b ≤ q) : b ^ T.card ≤ ∏ q ∈ T, q := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod hge

private theorem prod_distinct_primes_dvd {T : Finset ℕ} {X : ℕ}
    (hpr : ∀ q ∈ T, Nat.Prime q) (hdvd : ∀ q ∈ T, q ∣ X) :
    (∏ q ∈ T, q) ∣ X := by
  induction T using Finset.cons_induction with
  | empty => exact one_dvd X
  | cons q s hqs ih =>
    rw [Finset.prod_cons]
    have hq_pr : Nat.Prime q := hpr q (Finset.mem_cons_self q s)
    have hs_pr : ∀ r ∈ s, Nat.Prime r := fun r hr => hpr r (Finset.mem_cons_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      hq_pr.coprime_iff_not_dvd.mpr fun hqr =>
        hqs (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr r hr)).mp hqr) ▸ hr)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_cons_self q s))
      (ih hs_pr (fun r hr => hdvd r (Finset.mem_cons_of_mem hr)))

theorem higher_order_bonferroni_and_cubic_fourPrime_frontiers
    (S I_lt I_le : Finset ℕ) (A : ℕ → Finset ℕ) {M N : ℕ}
    (h_sub : I_lt ⊆ I_le) (hM : 3 ≤ M) :
    let B_lt := I_lt.biUnion (fun i => S ∩ A i)
    let B_le := I_le.biUnion (fun i => S ∩ A i)
    bonferroniTruncation S I_le A 4 + (bonferroniFourthDefect S I_le A : ℤ) = (B_le.card : ℤ) ∧
    bonferroniTruncation S I_le A 5 = (B_le.card : ℤ) + (bonferroniFifthDefect S I_le A : ℤ) ∧
    ((B_le.card - B_lt.card : ℕ) : ℤ) + bonferroniTruncation S I_lt A 4 ≤ bonferroniTruncation S I_le A 5 ∧
    (2 * M < (N + 1) ^ 3 →
      let S_src := OMC5iBER_Definition.omcStrictOddPrimeSources M
      let I_tail := (Finset.Icc (N + 1) (2 * M)).filter Nat.Prime
      let A_tail := fun q : ℕ => S_src.filter (fun s => q ∣ (2 * M - s) ∧ q < 2 * M - s)
      let B_tail := I_tail.biUnion (fun q => S_src ∩ A_tail q)
      (B_tail.card : ℤ) = (familyIntersectionMoment S_src I_tail A_tail 1 : ℤ) -
        (familyIntersectionMoment S_src I_tail A_tail 2 : ℤ) ∧
      bonferroniTruncation S_src I_tail A_tail 4 = bonferroniTruncation S_src I_tail A_tail 5) := by
  dsimp only
  have hB4_any : ∀ I : Finset ℕ,
      bonferroniTruncation S I A 4 + (bonferroniFourthDefect S I A : ℤ) =
        ((I.biUnion (fun i => S ∩ A i)).card : ℤ) := by
    intro I
    set B := I.biUnion (fun i => S ∩ A i)
    rw [bonferroniTruncation_eq_sum_site S I A (by norm_num)]
    unfold bonferroniFourthDefect
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    have h1 : (B.card : ℤ) = ∑ _x ∈ B, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun x hxB => ?_
    obtain ⟨i, hiI, hxi⟩ := Finset.mem_biUnion.mp hxB
    have hk1 : 1 ≤ (I.filter (fun j => x ∈ A j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiI, (Finset.mem_inter.mp hxi).2⟩⟩
    have hid := (OMCBitwiseOperations.window_sitewise_and_bonferroni_binomial_identities
      (r := 4) (by norm_num) hk1).2.1
    have hp : (-1 : ℤ) ^ (4 + 1) = -1 := by norm_num
    rw [hid, hp]; ring
  have hB5_any : ∀ I : Finset ℕ,
      bonferroniTruncation S I A 5 =
        ((I.biUnion (fun i => S ∩ A i)).card : ℤ) + (bonferroniFifthDefect S I A : ℤ) := by
    intro I
    set B := I.biUnion (fun i => S ∩ A i)
    rw [bonferroniTruncation_eq_sum_site S I A (by norm_num)]
    unfold bonferroniFifthDefect
    have h1 : (B.card : ℤ) = ∑ _x ∈ B, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hxB => ?_
    obtain ⟨i, hiI, hxi⟩ := Finset.mem_biUnion.mp hxB
    have hk1 : 1 ≤ (I.filter (fun j => x ∈ A j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiI, (Finset.mem_inter.mp hxi).2⟩⟩
    have hid := (OMCBitwiseOperations.window_sitewise_and_bonferroni_binomial_identities
      (r := 5) (by norm_num) hk1).2.1
    have hp : (-1 : ℤ) ^ (5 + 1) = 1 := by norm_num
    rw [hid, hp]; ring
  set B_lt := I_lt.biUnion (fun i => S ∩ A i)
  set B_le := I_le.biUnion (fun i => S ∩ A i)
  have hB_sub : B_lt ⊆ B_le := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i, h_sub hi, hxi⟩
  have hcard_le : B_lt.card ≤ B_le.card := Finset.card_le_card hB_sub
  have hstage : ((B_le.card - B_lt.card : ℕ) : ℤ) + bonferroniTruncation S I_lt A 4 ≤
      bonferroniTruncation S I_le A 5 := by
    rw [Nat.cast_sub hcard_le]
    have hlt4 := hB4_any I_lt
    have hle5 := hB5_any I_le
    have hd4 : (0 : ℤ) ≤ (bonferroniFourthDefect S I_lt A : ℤ) := Nat.cast_nonneg _
    have hd5 : (0 : ℤ) ≤ (bonferroniFifthDefect S I_le A : ℤ) := Nat.cast_nonneg _
    linarith
  refine ⟨hB4_any I_le, hB5_any I_le, hstage, ?_⟩
  intro h_cube
  have _ := hM
  set S_src := OMC5iBER_Definition.omcStrictOddPrimeSources M
  set I_tail := (Finset.Icc (N + 1) (2 * M)).filter Nat.Prime
  set A_tail := fun q : ℕ => S_src.filter (fun s => q ∣ (2 * M - s) ∧ q < 2 * M - s)
  set B_tail := I_tail.biUnion (fun q => S_src ∩ A_tail q)
  have hk_le2 : ∀ s ∈ S_src, (I_tail.filter (fun q => s ∈ A_tail q)).card ≤ 2 := by
    intro s hs_src
    by_contra hgt2
    obtain ⟨T₃, hT_sub, hT_card⟩ :=
      Finset.exists_subset_card_eq (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt2) : 3 ≤ _)
    have hs_pos : 3 ≤ s ∧ s ≤ M - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs_src).1)
    have h2Ms_pos : 1 ≤ 2 * M - s := by
      have := Nat.sub_add_cancel (by linarith : 1 ≤ M)
      exact Nat.le_sub_of_add_le (by linarith)
    have hprod_dvd : (∏ q ∈ T₃, q) ∣ 2 * M - s :=
      prod_distinct_primes_dvd
        (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).1).2)
        (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).2).2.1)
    have hpow_le : (N + 1) ^ 3 ≤ ∏ q ∈ T₃, q := by
      have hT3 : T₃.card = 3 := hT_card
      rw [← hT3]
      exact prod_primes_ge_pow fun q hq =>
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).1).1).1
    have hle_2M : ∏ q ∈ T₃, q ≤ 2 * M :=
      (Nat.le_of_dvd h2Ms_pos hprod_dvd).trans (Nat.sub_le _ _)
    linarith
  have hT2_eq : bonferroniTruncation S_src I_tail A_tail 2 = (B_tail.card : ℤ) := by
    rw [bonferroniTruncation_eq_sum_site S_src I_tail A_tail (by norm_num)]
    have h1 : (B_tail.card : ℤ) = ∑ _s ∈ B_tail, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun s hsB => ?_
    obtain ⟨q, hqI, hsq⟩ := Finset.mem_biUnion.mp hsB
    obtain ⟨hsS, hsA⟩ := Finset.mem_inter.mp hsq
    have hk1 : 1 ≤ (I_tail.filter (fun r => s ∈ A_tail r)).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqI, hsA⟩⟩
    exact ((OMCBitwiseOperations.window_sitewise_and_bonferroni_binomial_identities
      (r := 2) (by norm_num) hk1).2.2.2.2.1 (hk_le2 s hsS)).1
  have hT2_expand : bonferroniTruncation S_src I_tail A_tail 2 =
      (familyIntersectionMoment S_src I_tail A_tail 1 : ℤ) -
        (familyIntersectionMoment S_src I_tail A_tail 2 : ℤ) := by
    unfold bonferroniTruncation
    have hicc2 : Finset.Icc 1 2 = insert 1 {2} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h1).elim (fun h => Or.inl h.symm) (fun hlt => Or.inr (by linarith)),
        fun h => h.elim (fun hj => ⟨by linarith, by linarith⟩) (fun hj => ⟨by linarith, by linarith⟩)⟩
    rw [hicc2, Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  have h4_tail : bonferroniTruncation S_src I_tail A_tail 4 = (B_tail.card : ℤ) := by
    rw [bonferroniTruncation_eq_sum_site S_src I_tail A_tail (by norm_num)]
    rw [show (B_tail.card : ℤ) = ∑ _s ∈ B_tail, (1 : ℤ) by rw [Finset.sum_const, nsmul_eq_mul, mul_one]]
    refine Finset.sum_congr rfl fun s hsB => ?_
    obtain ⟨q, hqI, hsq⟩ := Finset.mem_biUnion.mp hsB; obtain ⟨hsS, hsA⟩ := Finset.mem_inter.mp hsq
    exact ((OMCBitwiseOperations.window_sitewise_and_bonferroni_binomial_identities
      (r := 4) (by norm_num) (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqI, hsA⟩⟩)).2.2.2.2.1 (hk_le2 s hsS)).2.1
  have h5_tail : bonferroniTruncation S_src I_tail A_tail 5 = (B_tail.card : ℤ) := by
    rw [bonferroniTruncation_eq_sum_site S_src I_tail A_tail (by norm_num)]
    rw [show (B_tail.card : ℤ) = ∑ _s ∈ B_tail, (1 : ℤ) by rw [Finset.sum_const, nsmul_eq_mul, mul_one]]
    refine Finset.sum_congr rfl fun s hsB => ?_
    obtain ⟨q, hqI, hsq⟩ := Finset.mem_biUnion.mp hsB; obtain ⟨hsS, hsA⟩ := Finset.mem_inter.mp hsq
    exact ((OMCBitwiseOperations.window_sitewise_and_bonferroni_binomial_identities
      (r := 5) (by norm_num) (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqI, hsA⟩⟩)).2.2.2.2.1 (hk_le2 s hsS)).2.2
  exact ⟨hT2_eq.symm.trans hT2_expand, h4_tail.trans h5_tail.symm⟩

private theorem potential_telescope_step (M : ℕ) : ∀ n : ℕ,
    idealPhysicalMassQ M - prefixPotentialAtQ M n =
      ∑ p ∈ (modularActiveOddStages M).filter (· ≤ n),
        stageDiscrepancyWeightQ M p * (stageSignedDiscrepancyInt M p : ℚ)
  | 0 => by
    have hempty : (modularActiveOddStages M).filter (· ≤ 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hq_in, hq0⟩ := Finset.mem_filter.mp hq
      have hq3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_in).1).1
      linarith
    have hsurv0 : prefixSurvAt M 0 = LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M := by
      unfold prefixSurvAt
      refine Finset.filter_eq_self.mpr fun R _ q hq_in hq0 => ?_
      have hq3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_in).1).1
      linarith
    have hall0 : (modularActiveOddStages M).filter (0 < ·) = modularActiveOddStages M := by
      refine Finset.filter_eq_self.mpr fun q hq_in => ?_
      have hq3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_in).1).1
      linarith
    unfold prefixPotentialAtQ idealPhysicalMassQ
    rw [hempty, hsurv0, hall0, Finset.sum_empty, sub_self]
  | n + 1 => by
    have ih := potential_telescope_step M n
    set P_M := modularActiveOddStages M
    by_cases hp : n + 1 ∈ P_M
    · set p := n + 1
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hp_ne0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
      have hsurv_n : prefixSurvAt M n = modularBeforeOdd M p := by
        unfold prefixSurvAt modularBeforeOdd
        refine Finset.filter_congr fun R _ => ⟨fun h q hq hlt => h q hq (Nat.le_of_lt_succ hlt),
          fun h q hq hle => h q hq (Nat.lt_succ_of_le hle)⟩
      have hnew_sub : modularNewHitsOdd M p ⊆ prefixSurvAt M n := by
        rw [hsurv_n]; exact Finset.inter_subset_left
      have hsurv_succ : prefixSurvAt M p = prefixSurvAt M n \ modularNewHitsOdd M p := by
        ext R
        rw [hsurv_n]
        simp only [prefixSurvAt, modularBeforeOdd, modularNewHitsOdd, modularStrictHitsOdd,
          Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨hRM, hall⟩
          refine ⟨⟨hRM, fun q hq hlt => hall q hq (le_of_lt hlt)⟩, fun ⟨_, hs⟩ => hall p hp le_rfl hs.2⟩
        · rintro ⟨⟨hRM, hlt_all⟩, hnot_new⟩
          refine ⟨hRM, fun q hq hle => ?_⟩
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact hlt_all q hq hlt
          · intro hprop
            exact hnot_new ⟨⟨hRM, hlt_all⟩, ⟨hRM, hprop⟩⟩
      have hcard_succ : ((prefixSurvAt M p).card : ℚ) =
          ((modularBeforeOdd M p).card : ℤ) - ((modularNewHitsOdd M p).card : ℤ) := by
        rw [hsurv_succ]
        have hcd := Finset.card_sdiff_add_card_eq_card hnew_sub
        rw [hsurv_n] at hcd ⊢
        have hle_c : (modularNewHitsOdd M p).card ≤ (modularBeforeOdd M p).card := by linarith
        have hsub_nat : (modularBeforeOdd M p \ modularNewHitsOdd M p).card =
            (modularBeforeOdd M p).card - (modularNewHitsOdd M p).card := Nat.eq_sub_of_add_eq hcd
        rw [hsub_nat, Nat.cast_sub hle_c]
        push_cast; rfl
      have hgt_split : P_M.filter (n < ·) = insert p (P_M.filter (p < ·)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hq, hgt⟩ => (eq_or_lt_of_le (Nat.succ_le_of_lt hgt)).elim (fun h => Or.inl h.symm)
            (fun hlt => Or.inr ⟨hq, hlt⟩),
          fun h => h.elim (fun hqp => by rw [hqp]; exact ⟨hp, Nat.lt_succ_self n⟩)
            (fun ⟨hq, hlt⟩ => ⟨hq, lt_trans (Nat.lt_succ_self n) hlt⟩)⟩
      have hp_not_gt : p ∉ P_M.filter (p < ·) := fun hm => (Finset.mem_filter.mp hm).2.false
      have hle_split : P_M.filter (· ≤ p) = insert p (P_M.filter (· ≤ n)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hq, hle⟩ => (lt_or_eq_of_le hle).elim (fun hlt => Or.inr ⟨hq, Nat.le_of_lt_succ hlt⟩) Or.inl,
          fun h => h.elim (fun hqp => by rw [hqp]; exact ⟨hp, le_rfl⟩)
            (fun ⟨hq, hle⟩ => ⟨hq, le_trans hle (Nat.le_succ n)⟩)⟩
      have hp_not_le : p ∉ P_M.filter (· ≤ n) := fun hm =>
        not_le_of_gt (Nat.lt_succ_self n) (Finset.mem_filter.mp hm).2
      have hstep_diff : prefixPotentialAtQ M n - prefixPotentialAtQ M p =
          stageDiscrepancyWeightQ M p * (stageSignedDiscrepancyInt M p : ℚ) := by
        unfold prefixPotentialAtQ stageDiscrepancyWeightQ stageIdealSurvivalRateQ stageSignedDiscrepancyInt
        change ((prefixSurvAt M n).card : ℚ) * (∏ q ∈ P_M.filter (n < ·), stageIdealSurvivalRateQ M q) -
            ((prefixSurvAt M p).card : ℚ) * (∏ q ∈ P_M.filter (p < ·), stageIdealSurvivalRateQ M q) = _
        rw [hgt_split, Finset.prod_insert hp_not_gt, hsurv_n, hcard_succ]
        unfold stageIdealSurvivalRateQ
        push_cast
        field_simp [hp_ne0]
        ring
      rw [hle_split, Finset.sum_insert hp_not_le]
      linarith
    · have hsurv_eq : prefixSurvAt M (n + 1) = prefixSurvAt M n := by
        unfold prefixSurvAt
        refine Finset.filter_congr fun R _ => ⟨fun h q hq hle => h q hq (le_trans hle (Nat.le_succ n)),
          fun h q hq hle => ?_⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact h q hq (Nat.le_of_lt_succ hlt)
        · exact absurd hq hp
      have hgt_eq : P_M.filter (n + 1 < ·) = P_M.filter (n < ·) := by
        ext q; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hq, hlt⟩ => ⟨hq, lt_trans (Nat.lt_succ_self n) hlt⟩, fun ⟨hq, hlt⟩ => ⟨hq, ?_⟩⟩
        exact lt_of_le_of_ne (Nat.succ_le_of_lt hlt) fun heq => hp (heq ▸ hq)
      have hle_eq : P_M.filter (· ≤ n + 1) = P_M.filter (· ≤ n) := by
        ext q; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hq, hle⟩ => ⟨hq, ?_⟩, fun ⟨hq, hle⟩ => ⟨hq, le_trans hle (Nat.le_succ n)⟩⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Nat.le_of_lt_succ hlt
        · exact absurd hq hp
      have hpot_eq : prefixPotentialAtQ M (n + 1) = prefixPotentialAtQ M n := by
        unfold prefixPotentialAtQ; rw [hsurv_eq, hgt_eq]
      rw [hpot_eq, hle_eq, ih]

private theorem orbit_single_site_hits {q_orb : ℕ} (M R : ℕ)
    (hq_orb : Nat.Prime q_orb) (hq_odd : 3 ≤ q_orb) :
    ((Finset.range q_orb).filter (fun a =>
      (R + a) % q_orb = M % q_orb ∨ (R + a) % q_orb = (q_orb - M % q_orb) % q_orb)).card =
      OMCsubgroupDefinitions.pairedRayClassCount q_orb (2 * M) := by
  set r₁ := M % q_orb
  set r₂ := (q_orb - r₁) % q_orb
  have hr₁_lt : r₁ < q_orb := Nat.mod_lt M hq_orb.pos
  have hr₂_lt : r₂ < q_orb := Nat.mod_lt _ hq_orb.pos
  have hbij : ((Finset.range q_orb).filter (fun a => (R + a) % q_orb = r₁ ∨ (R + a) % q_orb = r₂)).card =
      (({r₁, r₂} : Finset ℕ)).card := by
    have him : (Finset.range q_orb).filter (fun u => u = r₁ ∨ u = r₂) = {r₁, r₂} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e ▸ hr₁_lt) (fun e => e ▸ hr₂_lt), h⟩⟩
    rw [← him]
    refine Finset.card_bij (fun a _ => (R + a) % q_orb) ?_ ?_ ?_
    · intro a ha
      obtain ⟨_, hor⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_orb.pos), hor⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ < q_orb := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
      have h2 : a₂ < q_orb := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
      have hmod : Nat.ModEq q_orb a₁ a₂ := Nat.ModEq.add_left_cancel' R heq
      rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    · intro u hu
      obtain ⟨hu_rng, hor⟩ := Finset.mem_filter.mp hu
      have hu_lt : u < q_orb := Finset.mem_range.mp hu_rng
      set a := (u + q_orb - R % q_orb) % q_orb
      have ha_mod : (R + a) % q_orb = u := by
        have hR_lt : R % q_orb < q_orb := Nat.mod_lt R hq_orb.pos
        have hrew : R % q_orb + (u + q_orb - R % q_orb) = u + 1 * q_orb := by
          have := Nat.sub_add_cancel (by linarith : R % q_orb ≤ u + q_orb); linarith
        calc (R + a) % q_orb = (R % q_orb + a % q_orb) % q_orb := Nat.add_mod R a q_orb
          _ = ((R % q_orb) % q_orb + (u + q_orb - R % q_orb) % q_orb) % q_orb := by
              dsimp only [a]; rw [Nat.mod_eq_of_lt hR_lt, Nat.mod_mod]
          _ = (R % q_orb + (u + q_orb - R % q_orb)) % q_orb := (Nat.add_mod (R % q_orb) _ q_orb).symm
          _ = u := by rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_orb.pos), ha_mod ▸ hor⟩, ha_mod⟩
  rw [hbij]
  unfold OMCsubgroupDefinitions.pairedRayClassCount
  have h2_cop : Nat.Coprime q_orb 2 := hq_orb.coprime_iff_not_dvd.mpr fun hd2 => by
    have := Nat.le_of_dvd (by norm_num) hd2; linarith
  have hdvd_iff : q_orb ∣ 2 * M ↔ q_orb ∣ M :=
    ⟨fun h => h2_cop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩
  by_cases hdM : q_orb ∣ M
  · have hd2M : q_orb ∣ 2 * M := hdvd_iff.mpr hdM
    have hr1_0 : r₁ = 0 := Nat.mod_eq_zero_of_dvd hdM
    have hr2_0 : r₂ = 0 := by dsimp only [r₂]; rw [hr1_0, Nat.sub_zero, Nat.mod_self]
    rw [ite_eq_left hd2M, hr1_0, hr2_0]; simp
  · have hnd2M : ¬ (q_orb ∣ 2 * M) := fun h => hdM (hdvd_iff.mp h)
    rw [ite_eq_right hnd2M]
    have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero fun hz => hdM (Nat.dvd_of_mod_eq_zero hz)
    have hr_ne : r₁ ≠ r₂ := by
      intro heq
      dsimp only [r₂] at heq
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hq_orb.pos hr1_pos)] at heq
      have h2r : 2 * r₁ = q_orb := by have := Nat.sub_add_cancel hr₁_lt.le; linarith
      have hd2 : 2 ∣ q_orb := ⟨r₁, h2r.symm⟩
      rcases hq_orb.eq_one_or_self_of_dvd 2 hd2 with h | h <;> linarith
    exact Finset.card_pair hr_ne

theorem signed_stage_discrepancy_telescope_and_orbit_cancellation
    {M p q_orb P_per : ℕ} (S A_orb : Finset ℕ) (D_fn : ℕ → ℚ) (T_thresh : ℚ)
    (hM : 3 ≤ M) (hp : p ∈ modularActiveOddStages M)
    (hq_orb : Nat.Prime q_orb) (hq_odd : 3 ≤ q_orb) (hP1 : 1 ≤ P_per) (hdvd_per : q_orb ∣ P_per)
    (hA_ne : A_orb.Nonempty) :
    let R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
    let G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
    let corrCard := (modularSameEndpointPriorHits M p).card +
      (modularCrossEndpointPriorHits M p).card +
      (modularEndpointCorrectionOdd M p).card
    stageSignedDiscrepancyInt M p + (p : ℤ) * (corrCard : ℤ) = stageRawSignedErrorInt M p ∧
    (G_M.card : ℚ) = idealPhysicalMassQ M - cumulativeSignedDiscrepancyQ M ∧
    (0 < G_M.card ↔ cumulativeSignedDiscrepancyQ M < idealPhysicalMassQ M) ∧
    (G_M.card = 0 ↔ cumulativeSignedDiscrepancyQ M = idealPhysicalMassQ M) ∧
    (∑ a ∈ Finset.range q_orb, (translatedPhaseHits S M q_orb a).card) =
      OMCsubgroupDefinitions.pairedRayClassCount q_orb (2 * M) * S.card ∧
    (∑ a ∈ Finset.range P_per, translatedPhaseErrorInt S M q_orb a) = 0 ∧
    ((∑ a ∈ A_orb, D_fn a) < (A_orb.card : ℚ) * T_thresh → ∃ a ∈ A_orb, D_fn a < T_thresh) := by
  have _ := hP1
  dsimp only
  -- 1. 4-part raw error identity:
  have hraw_eq := (adapterB_unitModular_four_part_mur_conservation hM hp).2.1
  have herr_id : stageSignedDiscrepancyInt M p +
      (p : ℤ) * (((modularSameEndpointPriorHits M p).card +
        (modularCrossEndpointPriorHits M p).card +
        (modularEndpointCorrectionOdd M p).card : ℕ) : ℤ) =
      stageRawSignedErrorInt M p := by
    unfold stageSignedDiscrepancyInt stageRawSignedErrorInt
    rw [hraw_eq]; push_cast; ring
  -- 2. Pure-ℚ potential telescope at Q_max = isqrtExec (2 * M):
  set Q_max := Topologies.Domains.NaturalNumbers.isqrtExec (2 * M)
  have htel := potential_telescope_step M Q_max
  have hle_all : (modularActiveOddStages M).filter (· ≤ Q_max) = modularActiveOddStages M :=
    Finset.filter_eq_self.mpr fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hgt_emp : (modularActiveOddStages M).filter (Q_max < ·) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hq_in, hgt⟩ := Finset.mem_filter.mp hq
    exact not_le_of_gt hgt (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_in).1).2
  set R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
  set G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
  have hsurv_top : prefixSurvAt M Q_max = G_M := by
    ext R; simp only [prefixSurvAt, G_M, Finset.mem_filter]
    refine ⟨fun ⟨hRM, hno_hit⟩ => ⟨hRM, ?_⟩, fun ⟨hRM, hp_lo, hp_hi⟩ => ⟨hRM, fun q hq _ hprop => ?_⟩⟩
    · by_contra hnotG
      obtain ⟨hlo3, hlo_odd, hhi3, hhi_le, hhi_odd⟩ := mem_midpointOddRadiusFinset_endpoints hM hRM
      have hcomp_ep : ∀ x : ℕ, 3 ≤ x → x ≤ 2 * M → x % 2 = 1 → ¬ Nat.Prime x →
          x.minFac ∈ modularActiveOddStages M ∧ (Topologies.ModularTopologies.qrEncode x x.minFac).2 = 0 ∧ x.minFac < x :=
        fun x hx3 hx2M hx_odd hx_np => by
          have hm_pr : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
          have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
          have hm_ne2 : x.minFac ≠ 2 := fun h2 => by linarith [Nat.mod_eq_zero_of_dvd (h2 ▸ hm_dvd)]
          obtain ⟨_, hm_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec (by linarith) hx_np
          have hm_le : x.minFac ≤ Q_max := hm_sq.trans (by
            dsimp only [Q_max]; rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
              Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]; exact Nat.sqrt_le_sqrt hx2M)
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_ne hm_pr.two_le hm_ne2.symm), hm_le⟩, hm_pr⟩,
            Nat.mod_eq_zero_of_dvd hm_dvd, lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hx_np (heq ▸ hm_pr)⟩
      by_cases hplo : Nat.Prime (M - R)
      · obtain ⟨hm, hmod, hlt⟩ := hcomp_ep (M + R) hhi3 (hhi_le.trans (Nat.sub_le _ _)) hhi_odd (fun hphi => hnotG ⟨hplo, hphi⟩)
        exact hno_hit _ hm (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (Or.inr ⟨hmod, hlt⟩)
      · obtain ⟨hm, hmod, hlt⟩ := hcomp_ep (M - R) hlo3 ((Nat.sub_le M R).trans (by linarith)) hlo_odd hplo
        exact hno_hit _ hm (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (Or.inl ⟨hmod, hlt⟩)
    · have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
      rcases hprop with ⟨hmod, hlt⟩ | ⟨hmod, hlt⟩
      · rcases hp_lo.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | hself <;> linarith [hq_pr.two_le]
      · rcases hp_hi.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | hself <;> linarith [hq_pr.two_le]
  have hpot_top : prefixPotentialAtQ M Q_max = (G_M.card : ℚ) := by
    unfold prefixPotentialAtQ; rw [hsurv_top, hgt_emp, Finset.prod_empty, mul_one]
  rw [hpot_top, hle_all] at htel
  have hG_eq : (G_M.card : ℚ) = idealPhysicalMassQ M - cumulativeSignedDiscrepancyQ M := by
    unfold cumulativeSignedDiscrepancyQ; linarith
  have hG_pos_iff : 0 < G_M.card ↔ cumulativeSignedDiscrepancyQ M < idealPhysicalMassQ M := by
    rw [← (Nat.cast_pos (α := ℚ)), hG_eq]; constructor <;> intro h <;> linarith
  have hG_zero_iff : G_M.card = 0 ↔ cumulativeSignedDiscrepancyQ M = idealPhysicalMassQ M := by
    rw [← (Nat.cast_eq_zero (R := ℚ)), hG_eq]; constructor <;> intro h <;> linarith
  -- 3. Complete-orbit CRT phase cancellation:
  have horb_q : (∑ a ∈ Finset.range q_orb, (translatedPhaseHits S M q_orb a).card) =
      OMCsubgroupDefinitions.pairedRayClassCount q_orb (2 * M) * S.card := by
    have hswap : (∑ a ∈ Finset.range q_orb, (translatedPhaseHits S M q_orb a).card) =
        ∑ R ∈ S, ((Finset.range q_orb).filter (fun a =>
          (R + a) % q_orb = M % q_orb ∨ (R + a) % q_orb = (q_orb - M % q_orb) % q_orb)).card := by
      unfold translatedPhaseHits; simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl fun R _ => orbit_single_site_hits M R hq_orb hq_odd,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have horb_err0 : (∑ a ∈ Finset.range q_orb, translatedPhaseErrorInt S M q_orb a) = 0 := by
    unfold translatedPhaseErrorInt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, horb_q, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hper_err0 : (∑ a ∈ Finset.range P_per, translatedPhaseErrorInt S M q_orb a) = 0 := by
    obtain ⟨t, rfl⟩ := hdvd_per
    have hblock : ∀ k : ℕ, (∑ a ∈ Finset.range (q_orb * k), translatedPhaseErrorInt S M q_orb a) = 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.range (q_orb * (k + 1)) = Finset.range (q_orb * k) ∪ Finset.Ico (q_orb * k) (q_orb * (k + 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have hle_mul := Nat.mul_le_mul_left q_orb (Nat.le_succ k)
          exact ⟨fun hlt => (lt_or_ge x (q_orb * k)).elim Or.inl (fun hge => Or.inr ⟨hge, hlt⟩),
            fun h => h.elim (fun hlt => lt_of_lt_of_le hlt hle_mul) And.right⟩
        have hdisj : Disjoint (Finset.range (q_orb * k)) (Finset.Ico (q_orb * k) (q_orb * (k + 1))) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 => not_le_of_gt (Finset.mem_range.mp hx1) (Finset.mem_Ico.mp hx2).1
        rw [hsplit, Finset.sum_union hdisj, ih, zero_add]
        have hshift : (∑ a ∈ Finset.Ico (q_orb * k) (q_orb * (k + 1)), translatedPhaseErrorInt S M q_orb a) =
            ∑ b ∈ Finset.range q_orb, translatedPhaseErrorInt S M q_orb b := by
          refine Finset.sum_bij (fun a _ => a - q_orb * k) ?_ ?_ ?_ ?_
          · intro a ha; obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ha
            exact Finset.mem_range.mpr (Nat.sub_lt_left_of_lt_add hlo (by ring_nf at hhi ⊢; linarith))
          · intro a₁ ha₁ a₂ ha₂ heq
            linarith [Nat.sub_add_cancel (Finset.mem_Ico.mp ha₁).1, Nat.sub_add_cancel (Finset.mem_Ico.mp ha₂).1]
          · intro b hb; refine ⟨q_orb * k + b, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by nlinarith [Finset.mem_range.mp hb]⟩,
              Nat.add_sub_cancel_left _ _⟩
          · intro a ha
            have ha_eq : a = (a - q_orb * k) + k * q_orb := by have := Nat.sub_add_cancel (Finset.mem_Ico.mp ha).1; nlinarith
            have hhits_eq : translatedPhaseHits S M q_orb a = translatedPhaseHits S M q_orb (a - q_orb * k) := by
              unfold translatedPhaseHits; refine Finset.filter_congr fun R _ => ?_
              conv_lhs => rw [ha_eq, ← add_assoc, Nat.add_mul_mod_self_right]
            unfold translatedPhaseErrorInt; rw [hhits_eq]
        rw [hshift, horb_err0]
    exact hblock t
  have havg : (∑ a ∈ A_orb, D_fn a) < (A_orb.card : ℚ) * T_thresh → ∃ a ∈ A_orb, D_fn a < T_thresh := fun hlt => by
    have _ := hA_ne; by_contra hnone; push Not at hnone
    have hge := (show (A_orb.card : ℚ) * T_thresh = ∑ _a ∈ A_orb, T_thresh by rw [Finset.sum_const, nsmul_eq_mul]).le.trans
      (Finset.sum_le_sum hnone)
    linarith
  exact ⟨herr_id, hG_eq, hG_pos_iff, hG_zero_iff, horb_q, hper_err0, havg⟩

theorem fourPrime_frontier_bonferroni_trunc3 {M : ℕ} (hM : 3 ≤ M)
    (X_src I_up : Finset ℕ)
    (hX : ∀ x ∈ X_src, 3 ≤ x ∧ x ≤ M)
    (hI_prime : ∀ q ∈ I_up, Nat.Prime q)
    (h_four : ∀ q₁ ∈ I_up, ∀ q₂ ∈ I_up, ∀ q₃ ∈ I_up, ∀ q₄ ∈ I_up,
      q₁ < q₂ → q₂ < q₃ → q₃ < q₄ → 2 * M - 3 < q₁ * q₂ * q₃ * q₄) :
    let A_up := fun q : ℕ => X_src.filter (fun x => q ∣ (2 * M - x))
    let B_up := I_up.biUnion (fun q => X_src ∩ A_up q)
    (B_up.card : ℤ) = bonferroniTruncation X_src I_up A_up 3 := by
  dsimp only
  set A_up := fun q : ℕ => X_src.filter (fun x => q ∣ (2 * M - x))
  set B_up := I_up.biUnion (fun q => X_src ∩ A_up q)
  have hk_le3 : ∀ x ∈ X_src, (I_up.filter (fun q => x ∈ A_up q)).card ≤ 3 := by
    intro x hx; by_contra hgt3
    obtain ⟨T₄, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt3) : 4 ≤ _)
    have hne4 : T₄.Nonempty := Finset.card_pos.mp (by linarith)
    set q₁ := T₄.min' hne4; set S₃ := T₄.erase q₁
    have hc3 : S₃.card = 3 := by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hT_card]
    have hne3 : S₃.Nonempty := Finset.card_pos.mp (by linarith)
    set q₂ := S₃.min' hne3; set S₂ := S₃.erase q₂
    have hc2 : S₂.card = 2 := by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hc3]
    have hne2 : S₂.Nonempty := Finset.card_pos.mp (by linarith)
    set q₃ := S₂.min' hne2; set S₁ := S₂.erase q₃
    have hc1 : S₁.card = 1 := by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hc2]
    have hne1 : S₁.Nonempty := Finset.card_pos.mp (by linarith)
    set q₄ := S₁.min' hne1
    have hq4_S1 : q₄ ∈ S₁ := Finset.min'_mem _ _
    have hq4_S2 : q₄ ∈ S₂ := Finset.mem_of_mem_erase hq4_S1
    have hq3_S2 : q₃ ∈ S₂ := Finset.min'_mem _ _
    have hq4_S3 : q₄ ∈ S₃ := Finset.mem_of_mem_erase hq4_S2
    have hq3_S3 : q₃ ∈ S₃ := Finset.mem_of_mem_erase hq3_S2
    have hq2_S3 : q₂ ∈ S₃ := Finset.min'_mem _ _
    have hq1_T4 : q₁ ∈ T₄ := Finset.min'_mem _ _
    have hq2_T4 : q₂ ∈ T₄ := Finset.mem_of_mem_erase hq2_S3
    have hq3_T4 : q₃ ∈ T₄ := Finset.mem_of_mem_erase hq3_S3
    have hq4_T4 : q₄ ∈ T₄ := Finset.mem_of_mem_erase hq4_S3
    have h12 : q₁ < q₂ := lt_of_le_of_ne (Finset.min'_le _ _ hq2_T4) (Ne.symm (Finset.mem_erase.mp hq2_S3).1)
    have h23 : q₂ < q₃ := lt_of_le_of_ne (Finset.min'_le _ _ hq3_S3) (Ne.symm (Finset.mem_erase.mp hq3_S2).1)
    have h34 : q₃ < q₄ := lt_of_le_of_ne (Finset.min'_le _ _ hq4_S2) (Ne.symm (Finset.mem_erase.mp hq4_S1).1)
    have hmem_I : ∀ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ), q ∈ I_up ∧ q ∣ (2 * M - x) := fun q hq => by
      have hqT : q ∈ T₄ := by
        rcases Finset.mem_insert.mp hq with rfl | h2
        · exact hq1_T4
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact hq2_T4
          · exact (Finset.mem_insert.mp h3).elim (· ▸ hq3_T4) (fun h4 => (Finset.mem_singleton.mp h4) ▸ hq4_T4)
      obtain ⟨hqI, hxA⟩ := Finset.mem_filter.mp (hT_sub hqT)
      exact ⟨hqI, (Finset.mem_filter.mp hxA).2⟩
    have hdvd_prod := prod_distinct_primes_dvd (fun q hq => hI_prime q (hmem_I q hq).1) (fun q hq => (hmem_I q hq).2)
    have hprod_eq : (∏ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ), q) = q₁ * q₂ * q₃ * q₄ := by
      rw [Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, ((h12.trans h23).trans h34).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]), Finset.prod_pair h34.ne]; ring
    rw [hprod_eq] at hdvd_prod
    obtain ⟨hx3, hxM⟩ := hX x hx
    have h2Mx_pos : 1 ≤ 2 * M - x := Nat.le_sub_of_add_le (by linarith)
    have h2Mx_hi : 2 * M - x ≤ 2 * M - 3 := Nat.sub_le_sub_left hx3 (2 * M)
    have hle := (Nat.le_of_dvd h2Mx_pos hdvd_prod).trans h2Mx_hi
    exact not_lt_of_ge hle (h_four q₁ (Finset.mem_filter.mp (hT_sub hq1_T4)).1
      q₂ (Finset.mem_filter.mp (hT_sub hq2_T4)).1 q₃ (Finset.mem_filter.mp (hT_sub hq3_T4)).1
      q₄ (Finset.mem_filter.mp (hT_sub hq4_T4)).1 h12 h23 h34)
  symm; rw [bonferroniTruncation_eq_sum_site X_src I_up A_up (by norm_num)]
  rw [show (B_up.card : ℤ) = ∑ _x ∈ B_up, (1 : ℤ) by rw [Finset.sum_const, nsmul_eq_mul, mul_one]]
  refine Finset.sum_congr rfl fun x hxB => ?_
  obtain ⟨q, hqI, hxq⟩ := Finset.mem_biUnion.mp hxB; obtain ⟨hxS, hxA⟩ := Finset.mem_inter.mp hxq
  set k := (I_up.filter (fun r => x ∈ A_up r)).card
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqI, hxA⟩⟩
  have hk3 : k ≤ 3 := hk_le3 x hxS
  rw [(OMCBitwiseOperations.window_sitewise_and_bonferroni_binomial_identities (r := 3) (by norm_num) hk1).2.1,
    Nat.choose_eq_zero_of_lt (by linarith [Nat.sub_add_cancel hk1] : k - 1 < 3)]; simp

end

end ExactFlickerTheorem.Operations.OMC.OMCPairwiseOperations
