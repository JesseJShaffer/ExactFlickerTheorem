module

public import LimitsAndBounds.UniversalModularRestrictions
public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.LocalModularRestrictions

@[expose] public section

/-- Power-free unit residue lanes modulo `W`: unit residues in `[0, W)` that are neither unit QRs nor unit cubes mod `W`. -/
def powerFreeUnitLanes (W : ℕ) : Finset ℕ :=
  (Topologies.ModularTopologies.unitResidueFinset W).filter (fun r =>
    r ∉ Topologies.ModularSignatures.unitQuadraticResidues W ∧
    r ∉ Topologies.ModularSignatures.unitCubicResidues W)

/-- **`Step253b.powerFreeMURLaneSet` (`ResearchConvoBisections.pdf` p. 75):** -/
def powerFreeMURLaneSet (W_s M : ℕ) : Finset ℕ :=
  (Finset.range W_s).filter (fun r =>
    Nat.Coprime (Topologies.ModularTopologies.modularReflect W_s M r) W_s ∧
    (M + r) % W_s ∈ powerFreeUnitLanes W_s)

/-- Projects `#064`'s `FTDMLocalWindowSet` onto power-free unit lanes modulo `W_s`, retaining `(waveQuot, waveSlot)` quotients and RSC samples (`PREF-1/2/4`). -/
def filterWindowPowerFreeMURLanes {A lo hi : ℕ}
    (L : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMLocalWindowSet A lo hi) (W_s : ℕ) :
    Finset (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A) :=
  (L.carrier.filter (fun n => n % W_s ∈ powerFreeUnitLanes W_s)).image L.sampleAt

/-- Composable `ScopedFTDMCarrier` filter onto power-free unit lanes modulo `W_s` (`v1.5.5` Carrier Continuity Lock, zero decidability tactic). -/
def scopeCarrierPowerFreeMURLanes {A : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A) (W_s : ℕ) :
    FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A :=
  S.filterBy (fun s => if s.n % W_s ∈ powerFreeUnitLanes W_s then true else false)

private theorem coprime_mod_left_iff_local (a W : ℕ) :
    Nat.Coprime (a % W) W ↔ Nat.Coprime a W := by
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec W a, Nat.gcd_comm]

private theorem not_sq_and_not_cube_of_powerFreeUnitLane {W n : ℕ}
    (hW : 2 ≤ W) (h_lane : n % W ∈ powerFreeUnitLanes W) :
    (∀ T : ℕ, n ≠ T ^ 2) ∧ (∀ C : ℕ, n ≠ C ^ 3) := by
  unfold powerFreeUnitLanes at h_lane
  obtain ⟨hunit, hnot_qr, hnot_cb⟩ := Finset.mem_filter.mp h_lane
  unfold Topologies.ModularTopologies.unitResidueFinset at hunit
  obtain ⟨_, hcop_rem⟩ := Finset.mem_filter.mp hunit
  have hcop_n : Nat.Coprime n W := (coprime_mod_left_iff_local n W).mp hcop_rem
  refine ⟨?_, ?_⟩
  · intro T hsq
    subst hsq
    have hcop_T : Nat.Coprime T W := (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) T W).mp hcop_n
    have hcop_Tu : Nat.Coprime (T % W) W := (coprime_mod_left_iff_local T W).mpr hcop_T
    have hu_mem : T % W ∈ Topologies.ModularTopologies.unitResidueFinset W :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt T (by linarith)), hcop_Tu⟩
    apply hnot_qr
    unfold Topologies.ModularSignatures.unitQuadraticResidues
    rw [Finset.mem_image]
    refine ⟨T % W, hu_mem, ?_⟩
    rw [sq, ← Nat.mul_mod]
  · intro C hcb
    subst hcb
    have hcop_C : Nat.Coprime C W := (Nat.coprime_pow_left_iff (by norm_num : 0 < 3) C W).mp hcop_n
    have hcop_Cu : Nat.Coprime (C % W) W := (coprime_mod_left_iff_local C W).mpr hcop_C
    have hu_mem : C % W ∈ Topologies.ModularTopologies.unitResidueFinset W :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt C (by linarith)), hcop_Cu⟩
    apply hnot_cb
    unfold Topologies.ModularSignatures.unitCubicResidues
    rw [Finset.mem_image]
    refine ⟨C % W, hu_mem, ?_⟩
    exact Nat.ModEq.pow 3 (Nat.mod_modEq C W)

private theorem presenceCoarse9_PS_SQ_or_PS_C_zero_regs
    (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple) :
    (ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of I = .PS_SQ → I.k = 0 ∧ I.ell = 0) ∧
    (ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of I = .PS_C → I.k = 0 ∧ I.j = 0) := by
  unfold ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of
  by_cases hk : I.k == 0 <;> by_cases hj : I.j == 0 <;> by_cases hl : I.ell == 0
  · simp [hk, hj, hl]
  · simp only [hk, hj, hl]
    exact ⟨by simp, fun _ => ⟨beq_iff_eq.mp hk, beq_iff_eq.mp hj⟩⟩
  · simp only [hk, hj, hl]
    exact ⟨fun _ => ⟨beq_iff_eq.mp hk, beq_iff_eq.mp hl⟩, by simp⟩
  · simp [hk, hj, hl]
  · by_cases hk1 : I.k == 1 <;> simp [hk, hj, hl, hk1]
  · simp [hk, hj, hl]
  · simp [hk, hj, hl]
  · simp [hk, hj, hl]

private theorem pseudoSpecies_PS_SQ_or_PS_C_imp_power {n : ℕ} :
    (ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ → ∃ T : ℕ, n = T ^ 2) ∧
    (ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_C → ∃ C : ℕ, n = C ^ 3) := by
  rcases lt_or_ge n 2 with hlt2 | hn2
  · have hps_unit : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_UNIT := by
      interval_cases n <;> rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hps_unit] at h; cases h
    · rw [hps_unit] at h; cases h
  · have hn_pos : 1 ≤ n := by linarith
    set D := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n
    set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    have hreh := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn_pos
    unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue at hreh
    have hregs := presenceCoarse9_PS_SQ_or_PS_C_zero_regs I
    refine ⟨?_, ?_⟩
    · intro hpsq
      obtain ⟨hk0, hl0⟩ := hregs.1 hpsq
      dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at hk0 hl0
      have hR1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR D = 1 := by
        unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
        refine Finset.prod_eq_one fun p hp => ?_
        have h0 := (Finset.sum_eq_zero_iff.mp hk0) p hp
        dsimp only [D, ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat]
        rw [h0, pow_zero]
      have hC1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC D = 1 := by
        unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC
        refine Finset.prod_eq_one fun p hp => ?_
        have h0 := (Finset.sum_eq_zero_iff.mp hl0) p hp
        dsimp only [D, ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat]
        rw [h0, pow_zero]
      rw [hR1, hC1] at hreh
      exact ⟨ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D, by linarith⟩
    · intro hpc
      obtain ⟨hk0, hj0⟩ := hregs.2 hpc
      dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at hk0 hj0
      have hR1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR D = 1 := by
        unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
        refine Finset.prod_eq_one fun p hp => ?_
        have h0 := (Finset.sum_eq_zero_iff.mp hk0) p hp
        dsimp only [D, ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat]
        rw [h0, pow_zero]
      have hS1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D = 1 := by
        unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS
        refine Finset.prod_eq_one fun p hp => ?_
        have hsi := (Finset.sum_eq_zero_iff.mp hj0) p hp
        unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin at hsi
        have hsq0 : ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = 0 := by
          by_contra hne
          rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero hne), Nat.sub_zero] at hsi
          norm_num at hsi
        dsimp only [D, ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat]
        rw [hsq0, pow_zero]
      rw [hR1, hS1] at hreh
      exact ⟨ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC D, by linarith⟩

theorem powerFreeUnitLane_excludes_chain2_and_pure_cubes {W n : ℕ}
    (hW : 2 ≤ W) (h_lane : n % W ∈ powerFreeUnitLanes W) :
    ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
    ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_C := by
  obtain ⟨hnsq, hncb⟩ := not_sq_and_not_cube_of_powerFreeUnitLane hW h_lane
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨T, hT⟩ := pseudoSpecies_PS_SQ_or_PS_C_imp_power.1 h
    exact hnsq T hT
  · obtain ⟨C, hC⟩ := pseudoSpecies_PS_SQ_or_PS_C_imp_power.2 h
    exact hncb C hC

private theorem classify5Tuple_five_imp_presenceCoarse9
    (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple)
    (hj0_def : I.j0 = I.j - I.s) :
    let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I
    let ps := ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of I
    (sp = .SQ_A ∨ sp = .SQ_B ∨ sp = .SQ_SQ → ps = .PS_SQ) ∧
    (sp = .C_A → ps = .PS_C) ∧
    (sp = .C_C → I.s = 0 → ps = .PS_C) := by
  dsimp only
  unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
    ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of
  by_cases hk : I.k == 0 <;> by_cases hj : I.j == 0 <;> by_cases hl : I.ell == 0
  · simp [hk, hj, hl]
  · have hj0_t : (I.j0 == 0) = true := by
      rw [beq_iff_eq, hj0_def, beq_iff_eq.mp hj, Nat.zero_sub]
    by_cases hl1 : I.ell == 1 <;> by_cases hs0 : I.s == 0 <;> by_cases hB1 : I.B == 1 <;>
      simp [hk, hj, hl, hj0_t, hl1, hs0, hB1]
  · by_cases hj1 : I.j == 1 <;> by_cases hB1 : I.B == 1 <;> simp [hk, hj, hl, hj1, hB1]
  · have hj_ne0 : I.j ≠ 0 := by simpa using hj
    refine ⟨?_, ?_, ?_⟩
    · by_cases hj0 : I.j0 == 0
      · by_cases hl1 : I.ell == 1 <;> by_cases hs0 : I.s == 0 <;> by_cases hB1 : I.B == 1 <;>
          simp [hk, hj, hl, hj0, hl1, hs0, hB1]
      · simp [hk, hj, hl, hj0]
    · intro hca
      by_cases hj0 : I.j0 == 0
      · by_cases hs0 : I.s == 0
        · have hj0_eq := beq_iff_eq.mp hj0
          rw [hj0_def, beq_iff_eq.mp hs0, Nat.sub_zero] at hj0_eq
          exact False.elim (hj_ne0 hj0_eq)
        · by_cases hl1 : I.ell == 1 <;> by_cases hB1 : I.B == 1 <;>
            simp [hk, hj, hl, hj0, hl1, hs0, hB1] at hca
      · simp [hk, hj, hl, hj0] at hca
    · intro hcc hs0_eq
      have hj0_f : (I.j0 == 0) = false := by
        rw [beq_eq_false_iff_ne, hj0_def, hs0_eq, Nat.sub_zero]; exact hj_ne0
      simp [hk, hj, hl, hj0_f] at hcc
  · by_cases hk1 : I.k == 1 <;> simp [hk, hj, hl, hk1]
  · by_cases hj0 : I.j0 == 0 <;> simp [hk, hj, hl, hj0]
  · simp [hk, hj, hl]
  · by_cases hj0 : I.j0 == 0 <;> simp [hk, hj, hl, hj0]

private theorem exactSpecies_five_imp_pseudo_PS_SQ_or_PS_C {n : ℕ} (_hn2 : 2 ≤ n) :
    let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
    let ps := ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    (sp = .SQ_A ∨ sp = .SQ_B ∨ sp = .SQ_SQ → ps = .PS_SQ) ∧
    (sp = .C_A → ps = .PS_C) ∧
    (sp = .C_C → I.s = 0 → ps = .PS_C) :=
  classify5Tuple_five_imp_presenceCoarse9 (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n) rfl

/-- **`Step253b` Simultaneous Square & Pure-Cube Extinction Across All Waves `t ∈ ℕ` to `∞` (`ResearchConvoBisections.pdf` pp. 34, 75):** -/
theorem powerFreeMURLaneSet_simultaneous_five_species_extinction
    {W_s M r t : ℕ} (hW : 2 ≤ W_s) (hr : r ∈ powerFreeMURLaneSet W_s M)
    (h2 : 2 ≤ M + (t * W_s + r)) :
    let X_U := M + (t * W_s + r)
    let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf X_U
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of X_U
    (∀ T : ℕ, X_U ≠ T ^ 2) ∧
    (∀ C : ℕ, X_U ≠ C ^ 3) ∧
    sp ≠ .SQ_A ∧ sp ≠ .SQ_B ∧ sp ≠ .SQ_SQ ∧ sp ≠ .C_A ∧
    (sp = .C_C → 1 ≤ I.s) := by
  unfold powerFreeMURLaneSet at hr
  obtain ⟨_, _, h_lane⟩ := Finset.mem_filter.mp hr
  set X_U := M + (t * W_s + r)
  have hmod_eq : X_U % W_s = (M + r) % W_s := by
    have hexp : X_U = (M + r) + t * W_s := by ring
    rw [hexp, Nat.add_mul_mod_self_right]
  have hXU_lane : X_U % W_s ∈ powerFreeUnitLanes W_s := hmod_eq ▸ h_lane
  obtain ⟨hnsq, hncb⟩ := not_sq_and_not_cube_of_powerFreeUnitLane hW hXU_lane
  obtain ⟨hne_psq, hne_pc⟩ := powerFreeUnitLane_excludes_chain2_and_pure_cubes hW hXU_lane
  obtain ⟨hsq_imp, hca_imp, hcc_imp⟩ := exactSpecies_five_imp_pseudo_PS_SQ_or_PS_C h2
  refine ⟨hnsq, hncb,
    fun h => hne_psq (hsq_imp (Or.inl h)),
    fun h => hne_psq (hsq_imp (Or.inr (Or.inl h))),
    fun h => hne_psq (hsq_imp (Or.inr (Or.inr h))),
    fun h => hne_pc (hca_imp h), ?_⟩
  intro hcc
  by_contra hs_lt
  have hs0 : (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of X_U).s = 0 :=
    Nat.eq_zero_of_not_pos hs_lt
  exact hne_pc (hcc_imp hcc hs0)

/-- **`v1.5.5` Carrier Continuity: Simultaneous `.PS_SQ` & Five-Species Fiber Extinction on `scopeCarrierPowerFreeMURLanes S W_s`:** -/
theorem scopeCarrierPowerFreeMURLanes_five_species_empty {A W_s : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
    (hW : 2 ≤ W_s) :
    let S_pf := scopeCarrierPowerFreeMURLanes S W_s
    S_pf.pseudo9Fiber .PS_SQ = ∅ ∧
    S_pf.speciesFiber .SQ_A = ∅ ∧
    S_pf.speciesFiber .SQ_B = ∅ ∧
    S_pf.speciesFiber .SQ_SQ = ∅ ∧
    S_pf.speciesFiber .C_A = ∅ ∧
    (∀ n ∈ S_pf.speciesFiber .C_C, 1 ≤ (S_pf.sampleAt n).rsc5.s) := by
  set S_pf := scopeCarrierPowerFreeMURLanes S W_s
  have hcon := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.scopedFTDMCarrier_filterBy_and_gap_conservation
    S (fun s => if s.n % W_s ∈ powerFreeUnitLanes W_s then true else false)
  have hmem_lane : ∀ n ∈ S_pf.carrier, 2 ≤ n ∧ n % W_s ∈ powerFreeUnitLanes W_s := by
    intro n hn
    have hn_filt : n ∈ S.carrier.filter (fun m =>
        if (S.sampleAt m).n % W_s ∈ powerFreeUnitLanes W_s then true else false) := hcon.1 ▸ hn
    obtain ⟨hnS, hite⟩ := Finset.mem_filter.mp hn_filt
    have hsn : (S.sampleAt n).n = n := by rw [S.h_sample]; rfl
    rw [hsn] at hite
    by_cases hmem : n % W_s ∈ powerFreeUnitLanes W_s
    · exact ⟨S.h_pos n hnS, hmem⟩
    · simp [hmem] at hite
  have hemp_psq : S_pf.pseudo9Fiber .PS_SQ = ∅ := by
    rw [S_pf.h_pseudo9, Finset.eq_empty_iff_forall_notMem]
    intro n hn
    obtain ⟨hnC, hps⟩ := Finset.mem_filter.mp hn
    exact (powerFreeUnitLane_excludes_chain2_and_pure_cubes hW (hmem_lane n hnC).2).1 hps
  have hemp_sp : ∀ sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14,
      (sp = .SQ_A ∨ sp = .SQ_B ∨ sp = .SQ_SQ ∨ sp = .C_A) → S_pf.speciesFiber sp = ∅ := by
    intro sp hsp
    rw [S_pf.h_species, Finset.eq_empty_iff_forall_notMem]
    intro n hn
    obtain ⟨hnC, hsp_eq⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn2, hlane⟩ := hmem_lane n hnC
    obtain ⟨hne_psq, hne_pc⟩ := powerFreeUnitLane_excludes_chain2_and_pure_cubes hW hlane
    obtain ⟨hsq_imp, hca_imp, _⟩ := exactSpecies_five_imp_pseudo_PS_SQ_or_PS_C hn2
    rcases hsp with rfl | rfl | rfl | rfl
    · exact hne_psq (hsq_imp (Or.inl hsp_eq))
    · exact hne_psq (hsq_imp (Or.inr (Or.inl hsp_eq)))
    · exact hne_psq (hsq_imp (Or.inr (Or.inr hsp_eq)))
    · exact hne_pc (hca_imp hsp_eq)
  refine ⟨hemp_psq, hemp_sp .SQ_A (Or.inl rfl), hemp_sp .SQ_B (Or.inr (Or.inl rfl)),
    hemp_sp .SQ_SQ (Or.inr (Or.inr (Or.inl rfl))),
    hemp_sp .C_A (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
  intro n hn
  rw [S_pf.h_species] at hn
  obtain ⟨hnC, hcc⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn2, hlane⟩ := hmem_lane n hnC
  obtain ⟨_, hne_pc⟩ := powerFreeUnitLane_excludes_chain2_and_pure_cubes hW hlane
  obtain ⟨_, _, hcc_imp⟩ := exactSpecies_five_imp_pseudo_PS_SQ_or_PS_C hn2
  have hdec := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := 1) (n := n) le_rfl hn2
  have hrsc_eq : (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A n).rsc5 =
      ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n := hdec.2.2.2.2.2.2.1
  rw [S_pf.h_sample, hrsc_eq]
  by_contra hs_lt
  exact hne_pc (hcc_imp hcc (Nat.eq_zero_of_not_pos hs_lt))

end

end ExactFlickerTheorem.LimitsAndBounds.LocalModularRestrictions
