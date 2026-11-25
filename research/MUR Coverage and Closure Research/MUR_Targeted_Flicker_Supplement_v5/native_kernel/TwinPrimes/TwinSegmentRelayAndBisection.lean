module

public import TwinPrimes.TwinMod24ParityExclusion
public import Operations.OMC.QuotientWaveShearCRT
public import Operations.OvercomingSelbergParity
public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection

@[expose] public section

attribute [local instance 10] Classical.propDecidable

def FlickerWindowSurvival
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (K0 : ℕ) : Prop :=
  ∃ k : ℕ, K0 ≤ k ∧ TwinWaveFunctions.InFirstWaveSegment A k ∧
    ¬ TwinWaveFunctions.ObstructedByActiveWave A.p_curr k

/-- **`R8_FormalBridge.lean` Fix2 (`U7`, `U12`, `L4`, `L9`): Finite Structural `Candidates`, `Survivors` & `Failed` Sets:** -/
def twinCandidates (W lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc lo hi).filter (fun p => Nat.Coprime p W ∧ Nat.Coprime (p + 2) W)

noncomputable def twinSurvivors (W lo hi : ℕ) : Finset ℕ :=
  (twinCandidates W lo hi).filter TwinWaveFunctions.TwinAt

noncomputable def twinFailed (W lo hi : ℕ) : Finset ℕ :=
  (twinCandidates W lo hi).filter (fun p => ¬ TwinWaveFunctions.TwinAt p)

/-- **Rescued Stage-`s` Bilateral Twin Coset (`Branch • Lean Twin Primes.pdf` pp. 9, 17–18):** -/
def inBilateralTwinStageCoset (s k : ℕ) : Prop :=
  FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (TwinWaveFunctions.TwinMinus k) ∧
  FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (TwinWaveFunctions.TwinPlus k)

/-- **Stage-`s` Bisected M6.4 Conservation & Origin-Collimation Split Ledger (`TP-CC.pdf` §6):** -/
structure BilateralTwinBisectionLedger
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (K0 s : ℕ) where
  supply_As : ℕ
  T_minus_QS : ℕ
  T_plus_QS : ℕ
  J_both : ℕ
  twinWinners : ℕ
  rawActiveStrikes : ℕ
  wastedOnWheel_s : ℕ
  higherOmegaOverlap : ℕ
  h_m64_conservation :
    twinWinners + T_minus_QS + T_plus_QS = supply_As + J_both
  h_collimation_split :
    rawActiveStrikes = wastedOnWheel_s + T_minus_QS + T_plus_QS + higherOmegaOverlap
  h_witness_of_pos :
    1 ≤ twinWinners → FlickerWindowSurvival A K0

/-- **5-Window Sliding Matched-Filter Sub-Corridor Witness (`TP-CC.pdf` §6):** -/
structure FiveWindowMatchedFilterWitness
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (K0 s : ℕ) where
  W0 : BilateralTwinBisectionLedger A K0 s
  W1 : BilateralTwinBisectionLedger A K0 s
  W2 : BilateralTwinBisectionLedger A K0 s
  W3 : BilateralTwinBisectionLedger A K0 s
  W4 : BilateralTwinBisectionLedger A K0 s
  h_any_window_margin :
    (W0.T_minus_QS + W0.T_plus_QS < W0.supply_As + W0.J_both) ∨
    (W1.T_minus_QS + W1.T_plus_QS < W1.supply_As + W1.J_both) ∨
    (W2.T_minus_QS + W2.T_plus_QS < W2.supply_As + W2.J_both) ∨
    (W3.T_minus_QS + W3.T_plus_QS < W3.supply_As + W3.J_both) ∨
    (W4.T_minus_QS + W4.T_plus_QS < W4.supply_As + W4.J_both)

theorem flicker_survival_of_quotient_shear_margin
    {A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor} {K0 s : ℕ}
    (L : BilateralTwinBisectionLedger A K0 s)
    (h_qs_margin : L.T_minus_QS + L.T_plus_QS < L.supply_As + L.J_both) :
    FlickerWindowSurvival A K0 :=
  L.h_witness_of_pos (by linarith [L.h_m64_conservation])

theorem flicker_survival_of_collimation_waste_margin
    {A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor} {K0 s : ℕ}
    (L : BilateralTwinBisectionLedger A K0 s)
    (h_col_margin :
      L.rawActiveStrikes < L.supply_As + L.wastedOnWheel_s + L.J_both + L.higherOmegaOverlap) :
    FlickerWindowSurvival A K0 :=
  L.h_witness_of_pos (by linarith [L.h_m64_conservation, L.h_collimation_split])

theorem flicker_survival_of_five_window_filter
    {A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor} {K0 s : ℕ}
    (F : FiveWindowMatchedFilterWitness A K0 s) :
    FlickerWindowSurvival A K0 := by
  rcases F.h_any_window_margin with h0 | h1 | h2 | h3 | h4
  · exact flicker_survival_of_quotient_shear_margin F.W0 h0
  · exact flicker_survival_of_quotient_shear_margin F.W1 h1
  · exact flicker_survival_of_quotient_shear_margin F.W2 h2
  · exact flicker_survival_of_quotient_shear_margin F.W3 h3
  · exact flicker_survival_of_quotient_shear_margin F.W4 h4

private theorem isPseudoSquare_exists_sq {n : ℕ}
    (h : FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare n) :
    ∃ T : ℕ, 2 ≤ T ∧ n = T * T := by
  obtain ⟨hn2, hk0, hell0, _⟩ := h
  dsimp only [ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at hk0 hell0
  have hn1 : 1 ≤ n := by linarith
  set D := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n
  have hreh := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn1
  unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue at hreh
  have hR1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR D = 1 := by
    unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
    refine Finset.prod_eq_one fun p hp => ?_
    have h0 := (Finset.sum_eq_zero_iff.mp hk0) p hp
    dsimp only [D, ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat]
    rw [h0, pow_zero]
  have hC1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC D = 1 := by
    unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC
    refine Finset.prod_eq_one fun p hp => ?_
    have h0 := (Finset.sum_eq_zero_iff.mp hell0) p hp
    dsimp only [D, ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat]
    rw [h0, pow_zero]
  rw [hR1, hC1, one_mul, one_pow, mul_one, sq] at hreh
  set T := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D
  have hT2 : 2 ≤ T := by
    by_contra hlt2
    have hT1 : T ≤ 1 := by linarith
    have : T * T ≤ 1 * 1 := Nat.mul_le_mul hT1 hT1
    linarith
  exact ⟨T, hT2, hreh.symm⟩

/-- **Stage-`s` First-Segment Composite-Square Extinction (`Branch • Lean Twin Primes.pdf` p. 25):** -/
theorem stage_bisected_first_segment_zero_pseudoSquares
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) {s k : ℕ}
    (hs1 : 1 ≤ s) (hk_seg : TwinWaveFunctions.InFirstWaveSegment A k)
    (h_sub_sq4 : A.p_next ≤ (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s) ^ 2)
    (h_coset : inBilateralTwinStageCoset s k) :
    ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare (TwinWaveFunctions.TwinMinus k) ∧
    ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare (TwinWaveFunctions.TwinPlus k) := by
  refine ⟨?_, ?_⟩
  · intro hps
    obtain ⟨T, _, hT⟩ := isPseudoSquare_exists_sq hps
    exact TwinMod24ParityExclusion.twin_minus_never_square hk_seg.1 hT
  · intro hps
    obtain ⟨T, hT2, hT_eq⟩ := isPseudoSquare_exists_sq hps
    have hT_not_pr : ¬ Nat.Prime T := fun hT_pr =>
      (TwinMod24ParityExclusion.strict_first_segment_no_prime_squares A hk_seg hT_pr).2 hT_eq
    have hn_not_pr : ¬ Nat.Prime (TwinWaveFunctions.TwinPlus k) := by
      rw [hT_eq]
      intro hp
      rcases (Nat.dvd_prime hp).mp ⟨T, rfl⟩ with h1 | h2 <;> nlinarith
    have hn2 : 2 ≤ TwinWaveFunctions.TwinPlus k := by linarith [show 4 ≤ T * T by nlinarith]
    have hcop_n : Nat.Coprime (TwinWaveFunctions.TwinPlus k)
        (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s) :=
      ((FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
        (n := TwinWaveFunctions.TwinPlus k) hs1).2.2.2 hn2 hn_not_pr h_coset.2).1
    have hcop_T : Nat.Coprime T
        (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s) := by
      rw [hT_eq] at hcop_n
      exact (Nat.coprime_mul_iff_left.mp hcop_n).1
    have hq_le_min : FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s ≤ T.minFac :=
      FlickerWaveform.NumberLine_ObstructionDensity_Bisection.rough_prime_divisor_ge_q1 hs1 hcop_T
        (Nat.minFac_prime (by linarith)) (Nat.minFac_dvd T)
    have hmin_sq : T.minFac * T.minFac ≤ T := by
      simpa [sq] using Nat.minFac_sq_le_self (by linarith) hT_not_pr
    have hq2_le_T : (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s) ^ 2 ≤ T := by
      rw [sq]; exact le_trans (Nat.mul_le_mul hq_le_min hq_le_min) hmin_sq
    have hnext_le_T : A.p_next ≤ T := le_trans h_sub_sq4 hq2_le_T
    have hsq_le : A.p_next * A.p_next ≤ TwinWaveFunctions.TwinPlus k := by
      rw [hT_eq]; exact Nat.mul_le_mul hnext_le_T hnext_le_T
    linarith [hk_seg.2.2]

private theorem not_sq_and_not_cube_of_not_qr_cb {W n : ℕ}
    (hW : 2 ≤ W) (hcop : Nat.Coprime n W)
    (hn_qr : n % W ∉ Topologies.ModularSignatures.unitQuadraticResidues W)
    (hn_cb : n % W ∉ Topologies.ModularSignatures.unitCubicResidues W) :
    (∀ T : ℕ, n ≠ T * T) ∧ (∀ C : ℕ, n ≠ C ^ 3) := by
  have hcop_mod : ∀ a : ℕ, Nat.Coprime a W → a % W ∈ Topologies.ModularTopologies.unitResidueFinset W := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a (by linarith)), ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec W a, Nat.gcd_comm]; exact ha
  refine ⟨?_, ?_⟩
  · intro T hsq
    subst hsq
    have hcop_T : Nat.Coprime T W := (Nat.coprime_mul_iff_left.mp hcop).1
    apply hn_qr
    unfold Topologies.ModularSignatures.unitQuadraticResidues
    rw [Finset.mem_image]
    exact ⟨T % W, hcop_mod T hcop_T, (Nat.mul_mod T T W).symm⟩
  · intro C hcb
    subst hcb
    have hcop_C : Nat.Coprime C W :=
      (Nat.coprime_pow_left_iff (by norm_num : 0 < 3) C W).mp hcop
    apply hn_cb
    unfold Topologies.ModularSignatures.unitCubicResidues
    rw [Finset.mem_image]
    exact ⟨C % W, hcop_mod C hcop_C, Nat.ModEq.pow 3 (Nat.mod_modEq C W)⟩

/-- **Bilateral Power-Free Twin Lane Immunity (`Branch • Lean Twin Primes.pdf` pp. 9, 18):** -/
theorem twin_powerFree_lanes_zero_pseudoSquare_and_pureCube
    {W k : ℕ} (hW : 2 ≤ W) (hk : 1 ≤ k)
    (hcop : TwinWaveFunctions.StructuralAt W (TwinWaveFunctions.TwinMinus k))
    (hm_pf : TwinWaveFunctions.TwinMinus k % W ∉ Topologies.ModularSignatures.unitQuadraticResidues W ∧
             TwinWaveFunctions.TwinMinus k % W ∉ Topologies.ModularSignatures.unitCubicResidues W)
    (hp_pf : TwinWaveFunctions.TwinPlus k % W ∉ Topologies.ModularSignatures.unitQuadraticResidues W ∧
             TwinWaveFunctions.TwinPlus k % W ∉ Topologies.ModularSignatures.unitCubicResidues W) :
    ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare (TwinWaveFunctions.TwinMinus k) ∧
    ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare (TwinWaveFunctions.TwinPlus k) ∧
    ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPureCubeTower (TwinWaveFunctions.TwinMinus k) ∧
    ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPureCubeTower (TwinWaveFunctions.TwinPlus k) := by
  have hadd : TwinWaveFunctions.TwinMinus k + 2 = TwinWaveFunctions.TwinPlus k := by
    unfold TwinWaveFunctions.TwinMinus TwinWaveFunctions.TwinPlus
    linarith [Nat.sub_add_cancel (show 1 ≤ 6 * k by linarith)]
  have hcop_m : Nat.Coprime (TwinWaveFunctions.TwinMinus k) W := hcop.1
  have hcop_p : Nat.Coprime (TwinWaveFunctions.TwinPlus k) W := hadd ▸ hcop.2
  have hm_no := not_sq_and_not_cube_of_not_qr_cb hW hcop_m hm_pf.1 hm_pf.2
  have hp_no := not_sq_and_not_cube_of_not_qr_cb hW hcop_p hp_pf.1 hp_pf.2
  have hm2 : 2 ≤ TwinWaveFunctions.TwinMinus k := by
    unfold TwinWaveFunctions.TwinMinus; linarith [Nat.sub_add_cancel (show 1 ≤ 6 * k by linarith)]
  have hp2 : 2 ≤ TwinWaveFunctions.TwinPlus k := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hps; obtain ⟨T, _, hT⟩ := isPseudoSquare_exists_sq hps; exact hm_no.1 T hT
  · intro hps; obtain ⟨T, _, hT⟩ := isPseudoSquare_exists_sq hps; exact hp_no.1 T hT
  · intro hcb
    obtain ⟨_, C, _, hC⟩ :=
      (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.modelB_rank_one_dichotomy_and_cube_split hm2).2.2.1 hcb
    exact hm_no.2 C hC
  · intro hcb
    obtain ⟨_, C, _, hC⟩ :=
      (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.modelB_rank_one_dichotomy_and_cube_split hp2).2.2.1 hcb
    exact hp_no.2 C hC

/-- **`U11` (`RETURN-TRANSFER`) & `U12` (`R8_FormalBridge.lean` Fix2): Candidate Partition, Selected-Mask Residual Transfer & Strict-Loss Implication:** -/
theorem r8_candidates_partition_strict_loss_and_return_transfer
    {W B lo hi j : ℕ} (Q : Finset ℕ) (_hq_ndvd : ∀ q ∈ Q, ¬ (q ∣ B)) :
    let L_Q := ∏ q ∈ Q, q
    let rawUnstruck := fun idx : ℕ => (Finset.range B).filter (fun u =>
      TwinWaveFunctions.StructuralAt W u ∧
      ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B idx u) ∧ ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B idx u))
    let S_j := (rawUnstruck j).filter (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B j u))
    let H_j := (rawUnstruck j).filter (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B j u))
    let S_ret := (rawUnstruck (j + L_Q)).filter (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B (j + L_Q) u))
    let H_ret := (rawUnstruck (j + L_Q)).filter (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B (j + L_Q) u))
    Disjoint (twinSurvivors W lo hi) (twinFailed W lo hi) ∧
    twinSurvivors W lo hi ∪ twinFailed W lo hi = twinCandidates W lo hi ∧
    (twinCandidates W lo hi).card = (twinSurvivors W lo hi).card + (twinFailed W lo hi).card ∧
    ((twinFailed W lo hi).card < (twinCandidates W lo hi).card →
      ∃ p ∈ twinCandidates W lo hi, TwinWaveFunctions.TwinAt p) ∧
    rawUnstruck (j + L_Q) = rawUnstruck j ∧
    S_ret.card + H_ret.card = S_j.card + H_j.card ∧
    ((S_ret.card : ℤ) - (S_j.card : ℤ) = (H_j.card : ℤ) - (H_ret.card : ℤ)) := by
  dsimp only
  have hdisj : Disjoint (twinSurvivors W lo hi) (twinFailed W lo hi) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : twinSurvivors W lo hi ∪ twinFailed W lo hi = twinCandidates W lo hi :=
    Finset.filter_union_filter_not_eq TwinWaveFunctions.TwinAt (twinCandidates W lo hi)
  have hcard : (twinCandidates W lo hi).card =
      (twinSurvivors W lo hi).card + (twinFailed W lo hi).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hraw_eq :
      (Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B (j + ∏ q ∈ Q, q) u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B (j + ∏ q ∈ Q, q) u)) =
      (Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B j u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B j u)) := by
    refine Finset.filter_congr fun u _ => and_congr_right fun _ => forall₂_congr fun q hq => ?_
    have hq_dvd_L : q ∣ (∏ q' ∈ Q, q') * B :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hq) B
    have hlo_eq : TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u =
        TwinWaveFunctions.twinWaveLower B j u + (∏ q' ∈ Q, q') * B := by
      unfold TwinWaveFunctions.twinWaveLower; ring
    have hhi_eq : TwinWaveFunctions.twinWaveUpper B (j + ∏ q' ∈ Q, q') u =
        TwinWaveFunctions.twinWaveUpper B j u + (∏ q' ∈ Q, q') * B := by
      unfold TwinWaveFunctions.twinWaveUpper; ring
    rw [hlo_eq, hhi_eq, Nat.dvd_add_left hq_dvd_L, Nat.dvd_add_left hq_dvd_L]
  have hsplit : ∀ (idx : ℕ) (U : Finset ℕ),
      (U.filter (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B idx u))).card +
      (U.filter (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B idx u))).card =
        U.card := by
    intro idx U
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      Finset.filter_union_filter_not_eq]
  have htransfer :
      (((Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B (j + ∏ q' ∈ Q, q') u))).filter
        (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u))).card +
      (((Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B (j + ∏ q' ∈ Q, q') u))).filter
        (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u))).card =
      (((Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B j u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B j u))).filter
        (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B j u))).card +
      (((Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B j u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B j u))).filter
        (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B j u))).card := by
    rw [hsplit, hsplit, hraw_eq]
  refine ⟨hdisj, hunion, hcard, ?_, hraw_eq, htransfer, ?_⟩
  · intro hlt
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (twinSurvivors W lo hi).card by linarith)
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  · have hz : (((((Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B (j + ∏ q' ∈ Q, q') u))).filter
        (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u))).card : ℤ) +
      ((((Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B (j + ∏ q' ∈ Q, q') u))).filter
        (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B (j + ∏ q' ∈ Q, q') u))).card : ℤ)) =
      (((((Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B j u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B j u))).filter
        (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B j u))).card : ℤ) +
      ((((Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B j u) ∧
                 ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B j u))).filter
        (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B j u))).card : ℤ)) := by
      exact_mod_cast htransfer
    linarith

/-- **`K09-008` Arbitrary-Candidate Twin Multiplicity Balance (`|S| + Q_S = |Z_S| + I_S` & `C_S < |S| ↔ Z_S.Nonempty`):**
    For any finite candidate start set `S` and finite stage alphabet `J` (`m_J(x) = #{q ∈ J | (q ∣ x ∧ q < x) ∨ (q ∣ (x+2) ∧ q < x+2)}`),
    `S.card + ∑_{x ∈ S} (m_J x - 1) = (S.filter (m_J · = 0)).card + ∑_{x ∈ S} m_J x` with zero truncation error! -/
theorem arbitrary_twin_candidate_multiplicity_balance (S J : Finset ℕ) :
    let mOf := fun x : ℕ => (J.filter (fun q => (q ∣ x ∧ q < x) ∨ (q ∣ (x + 2) ∧ q < x + 2))).card
    let Z_S := S.filter (fun x => mOf x = 0)
    let I_S := ∑ x ∈ S, mOf x
    let Q_S := ∑ x ∈ S, (mOf x - 1)
    let C_S := I_S - Q_S
    Q_S ≤ I_S ∧
    S.card + Q_S = Z_S.card + I_S ∧
    C_S + Z_S.card = S.card ∧
    (C_S < S.card ↔ Z_S.Nonempty) := by
  dsimp only
  set mOf := fun x : ℕ => (J.filter (fun q => (q ∣ x ∧ q < x) ∨ (q ∣ (x + 2) ∧ q < x + 2))).card
  have hQ_le : (∑ x ∈ S, (mOf x - 1)) ≤ ∑ x ∈ S, mOf x :=
    Finset.sum_le_sum fun x _ => Nat.sub_le (mOf x) 1
  have hbal : S.card + (∑ x ∈ S, (mOf x - 1)) =
      (S.filter (fun x => mOf x = 0)).card + ∑ x ∈ S, mOf x := by
    rw [Finset.card_eq_sum_ones, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases h : mOf x with
    | zero => simp
    | succ k => simp; linarith
  have hC_bal : ((∑ x ∈ S, mOf x) - ∑ x ∈ S, (mOf x - 1)) +
      (S.filter (fun x => mOf x = 0)).card = S.card := by
    linarith [Nat.sub_add_cancel hQ_le]
  refine ⟨hQ_le, hbal, hC_bal, ?_⟩
  change ((∑ x ∈ S, mOf x) - ∑ x ∈ S, (mOf x - 1)) < S.card ↔ (S.filter (fun x => mOf x = 0)).Nonempty
  rw [← Finset.card_pos]
  constructor <;> intro h <;> linarith

/-- **`U12` (`R8_FormalBridge.lean` Fix2, `L8`–`L10`): Host-Validated Conditional All-`H` Twin-Prime Bridge (Generalized to Growing Support `W_fn H`):** -/
theorem allH_twin_of_independent_unique_loss_bound
    {W_fn lower upper bound : ℕ → ℕ}
    (hBeyond : ∀ H : ℕ, H < lower H)
    (hUpper : ∀ H : ℕ, (twinFailed (W_fn H) (lower H) (upper H)).card ≤ bound H)
    (hStrict : ∀ H : ℕ, bound H < (twinCandidates (W_fn H) (lower H) (upper H)).card) :
    ∀ H : ℕ, ∃ p : ℕ, H < p ∧
      p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      (p + 2) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  intro H
  have hlt := lt_of_le_of_lt (hUpper H) (hStrict H)
  obtain ⟨p, hp_cand, hp_twin⟩ :=
    (r8_candidates_partition_strict_loss_and_return_transfer
      (W := W_fn H) (B := 1) (lo := lower H) (hi := upper H) (j := 0) ∅ (by simp)).2.2.2.1 hlt
  have hp_lo : lower H ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_cand).1).1
  exact ⟨p, lt_of_lt_of_le (hBeyond H) hp_lo, hp_twin.1, hp_twin.2⟩

theorem counter_case_refuted_at_segment
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
    (hp5 : 5 ≤ A.p_curr) (K0 : ℕ)
    (h_flicker : FlickerWindowSurvival A K0)
    (h_counter_case : ∀ k : ℕ, K0 ≤ k → ¬ TwinWaveFunctions.IsTwinPrimeSlot k) :
    False := by
  obtain ⟨k, hk0, hk_seg, hnot_obs⟩ := h_flicker
  exact hnot_obs (TwinReciprocalSegmentReduction.reciprocal_segment_reduction_proved A hp5 k hk_seg
    (h_counter_case k hk0))

theorem unbounded_twin_primes_from_bisected_collimation
    (h_ledger_family :
      ∀ K0 : ℕ, ∃ (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
        (_hp5 : 5 ≤ A.p_curr) (s : ℕ) (L : BilateralTwinBisectionLedger A K0 s),
        L.rawActiveStrikes <
          L.supply_As + L.wastedOnWheel_s + L.J_both + L.higherOmegaOverlap) :
    ∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ TwinWaveFunctions.IsTwinPrimeSlot k := by
  intro K0
  obtain ⟨A, hp5, _, L, hcol⟩ := h_ledger_family K0
  have hsurv := flicker_survival_of_collimation_waste_margin L hcol
  by_contra hno
  push Not at hno
  exact counter_case_refuted_at_segment A hp5 K0 hsurv hno

end
end ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
