module

public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
public import FlickerWaveform.ExactFlicker
public import Goldbach.FubiniCellTranspose6dPlacement
public import Goldbach.CountercaseGoldbachRules
public import Operations.OvercomingSelbergParity

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.ExactFlickerGeneralizedGoldbachBinary

@[expose] public section

/-- **FTDM-Modulated Bilateral Goldbach Carrier (`v1.5.5`, `PREF-1` Quotients + `PREF-2` Untrimmed Fibers + `PREF-4` RSC Identities):**
    Embeds `#088`'s 100%-computable `BilateralFTDMPairCarrier A W M` (`FTDMLocalWindowSet A 2 (2 * M)`, `(waveQuot, waveSlot)`,
    LPF/GPF `(divisor, cofactor)`, `PairedWaveShearAddress`, and `TDMTimeSlot`) alongside `#042`'s forward
    `mirroredGoldbachFlickerPoly A M` (`M_E`) projection! -/
structure GoldbachModulatedCarrier (A W M : ℕ) where
  bilateral : Operations.OMC.QuotientWaveShearCRT.BilateralFTDMPairCarrier A W M
  pairSampleAt : ℕ →
    FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A ×
    FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A

def buildGoldbachModulatedCarrier (A W M : ℕ) (hW : 0 < W) : GoldbachModulatedCarrier A W M :=
  let B := Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW
    (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M)
  { bilateral := B
    pairSampleAt := fun r => (B.loSample r, B.hiSample r) }

noncomputable def GoldbachModulatedCarrier.flickerPoly {A W M : ℕ}
    (C : GoldbachModulatedCarrier A W M) : Polynomial (MvPolynomial (Fin 5) ℤ) :=
  ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime,
    let I := (C.pairSampleAt (M - p)).2.rsc5
    Polynomial.monomial p
      ((MvPolynomial.X 0) ^ I.k * (MvPolynomial.X 1) ^ I.j0 *
       (MvPolynomial.X 2) ^ I.ell * (MvPolynomial.X 3) ^ I.s * (MvPolynomial.X 4) ^ I.B)

local instance instDecidablePredInStageCoset (s : ℕ) :
    DecidablePred (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s) :=
  fun n => decidable_of_iff
    ((n ≤ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageMaxPrime s ∧ Nat.Prime n) ∨
     (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageMaxPrime s < n ∧
      Nat.Coprime n (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s)))
    Iff.rfl

local instance instDecidablePredUnifiedPrimeCarrier :
    DecidablePred (· ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) :=
  fun p => decidable_of_iff (Nat.Prime p) Iff.rfl

/-- **Asymptotic Fubini–Flicker Margin Family (`M > M_prefix`, `v1.7.0` Repair 3c Subset-Generalized):**
    Explicit zero-postulate producer interface packaging a cell-selected `S_sel ⊆ subHalfLowerPrimeRadii M`
    and its Fubini cell-transpose `ParityBypassCertificate` above the constructive prefix cutoff `M_prefix`. -/
def FubiniFlickerMarginAbove (M_prefix : ℕ) : Prop :=
  ∀ M : ℕ, M_prefix < M →
    LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
    ∃ S_sel : Finset ℕ,
      S_sel ⊆ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M ∧
      ∃ P : Operations.OvercomingSelbergParity.ParityBypassCertificate,
        P.A_supply = S_sel.card ∧
        P.C_credit = 0 ∧
        P.O_actual = (S_sel.filter
          (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card

/-- **`Step253a`–`Step253c` Stage-`s` Bisected Zero-Slack Quotient-Shear & Peano Margin Family (`ResearchConvoBisections.pdf` p. 75):** -/
def ZeroSlackQuotientShearPeanoMarginAbove (M_prefix s : ℕ) : Prop :=
  ∀ M : ℕ, M_prefix < M →
    LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
    let W_s := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
    let q_next := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s
    let R_s := (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).filter
      (fun r => FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (M + r))
    let M_cof := (Finset.Icc q_next ((2 * M) / q_next)).filter (fun m => Nat.Coprime m W_s)
    (∑ m ∈ M_cof, (Operations.OMC.QuotientWaveShearCRT.quotientShearUpperFiber M R_s m).card) < R_s.card

/-- **Uniform 6-Lane 5-Term Parent-Prime-Corrected MUR Margin Family (`M > M_prefix`, `Primes Minus One Modulo` pp. 44–45):** -/
def FiveTermMURMarginAbove (M_prefix : ℕ) : Prop :=
  ∀ M : ℕ, M_prefix < M →
    LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
    ∀ L : Operations.MUR.MURsummation.FiveTermMURLedger M,
      L.A_ge7 = (Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M).card →
      L.G_ge7 = ((Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M).filter (fun r =>
        (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card →
      L.G_ge7 + L.I_div = L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral →
      L.I_div < L.A_ge7 + L.P_self + L.R_intra + L.R_bilateral

/-- **4th Direct FTDM / `M_E` Selector Deconstruction Margin Family (`v1.5.5` Carrier Continuity Lock):** -/
def FTDMFlickerSelectorMarginAbove (A M_prefix : ℕ) : Prop :=
  ∀ M : ℕ, M_prefix < M →
    LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
    let S_comp := Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A
    let C := buildGoldbachModulatedCarrier A 1 M Nat.one_pos
    (∑ sp ∈ S_comp,
      (((Finset.Icc 3 M).filter Nat.Prime).filter
        (fun p => (C.pairSampleAt (M - p)).2.species14 = sp)).card) <
      ((Finset.Icc 3 M).filter Nat.Prime).card

/-- **5th Direct `#098 → #113` Midpoint Wave-Activation Producer Family (`v1.7.0` Repair 5a):** -/
def MidpointWaveActivationAbove (M_prefix : ℕ) : Prop :=
  ∀ M : ℕ, M_prefix < M →
    LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
    Nonempty (limits.EvenToMidpointRelationships.MidpointWaveActivationWitness M)

private theorem dispatch_even_from_midpoint_closure
    {M_prefix : ℕ}
    (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_above : ∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      ∃ p₁ p₂ : ℕ,
        p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₁ ≤ p₂ ∧ p₁ + p₂ = E := by
  intro E h4 hEven
  have h2M : 2 * (E / 2) = E := limits.EvenToMidpointRelationships.even_eq_two_mul_midpointOf hEven
  set M := E / 2
  have hM2 : 2 ≤ M := by linarith
  have hpair : Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
    rcases le_or_gt M M_prefix with hle | hgt
    · exact h_prefix M hM2 hle
    · rcases eq_or_lt_of_le hM2 with hM_eq2 | hgt2
      · rw [← hM_eq2]; exact ValidGoldbachEvenRules.goldbach_four
      · rcases ValidGoldbachEvenRules.goldbach_or_residualMidpoint (Nat.succ_le_of_lt hgt2) with hgb | hres
        · exact hgb
        · exact h_above M hgt hres
  rw [h2M] at hpair
  obtain ⟨G⟩ := hpair
  exact ⟨G.p₁, G.p₂, G.hp₁, G.hp₂, G.h_le, G.h_sum⟩

theorem goldbachPrimePair_of_ftdm_modulated_carrier {A W M r : ℕ}
    (hA : 1 ≤ A) (hW : 0 < W) (hr_lt : r < M) (hr_lo : 2 ≤ M - r)
    (h_pa : let C := buildGoldbachModulatedCarrier A W M hW
            (C.pairSampleAt r).1.species14 = .P_A ∧ (C.pairSampleAt r).2.species14 = .P_A) :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M),
      G.p₁ = M - r ∧ G.p₂ = M + r := by
  have hMr2 : 2 ≤ M + r := le_trans hr_lo ((Nat.sub_le M r).trans (Nat.le_add_right M r))
  have hs_lo := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := A) hA hr_lo).2.2.2.2.2.2.2.2.2.1.1
  have hs_hi := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := A) hA hMr2).2.2.2.2.2.2.2.2.2.1.1
  have hp_lo : Nat.Prime (M - r) := hs_lo.mp h_pa.1
  have hp_hi : Nat.Prime (M + r) := hs_hi.mp h_pa.2
  exact limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius hr_lt hp_lo hp_hi

theorem buildGoldbachModulatedCarrier_flickerPoly_eq {A W M : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W) :
    (buildGoldbachModulatedCarrier A W M hW).flickerPoly =
      FlickerWaveform.ExactSpeciesBridge.mirroredGoldbachFlickerPoly A M := by
  unfold GoldbachModulatedCarrier.flickerPoly
    FlickerWaveform.ExactSpeciesBridge.mirroredGoldbachFlickerPoly
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp_icc, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpM⟩ := Finset.mem_Icc.mp hp_icc
  have hMir_eq : M + (M - p) = 2 * M - p :=
    (Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hpM])).symm
  have h2_le : 2 ≤ 2 * M - p := by linarith [Nat.sub_add_cancel (by linarith : p ≤ 2 * M)]
  have hrsc := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := A) hA h2_le).2.2.2.2.2.2.1
  dsimp only [buildGoldbachModulatedCarrier,
    Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier,
    FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet,
    FlickerWaveform.ExactSpeciesBridge.wavesetFlicker5MarkerPoly]
  rw [hMir_eq, hrsc, Nat.div_add_mod (2 * M - p) A]

private theorem reflectedBucket_eq_modulated_carrier_bucket {A W M : ℕ}
    (hA : 1 ≤ A) (hW : 0 < W)
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) :
    let C := buildGoldbachModulatedCarrier A W M hW
    ((Finset.Icc 3 M).filter Nat.Prime).filter (fun p => (C.pairSampleAt (M - p)).2.species14 = sp) =
      FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket sp M := by
  dsimp only
  unfold FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket
  refine Finset.filter_congr fun p hp => ?_
  obtain ⟨hp3, hpM⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  have hMir_eq : M + (M - p) = 2 * M - p :=
    (Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hpM])).symm
  have h2_le : 2 ≤ 2 * M - p := by linarith [Nat.sub_add_cancel (by linarith : p ≤ 2 * M)]
  have hsp := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := A) hA h2_le).2.2.2.2.2.2.2.2.2.1.2.1
  change (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A (M + (M - p))).species14 = sp ↔
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (2 * M - p) = sp
  rw [hMir_eq, hsp]

theorem binary_goldbach_from_prefix_and_fubini_flicker
    {M_prefix : ℕ}
    (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_asymp : FubiniFlickerMarginAbove M_prefix) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      ∃ p₁ p₂ : ℕ,
        p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₁ ≤ p₂ ∧ p₁ + p₂ = E := by
  refine dispatch_even_from_midpoint_closure h_prefix fun M hgt hres => ?_
  obtain ⟨S_sel, h_sub, P, h1, h2, h3⟩ := h_asymp M hgt hres
  exact SemiprimeWitnessLock.parityBypass_on_subHalf_subset_yields_goldbachPrimePair h_sub P h1 h2 h3

theorem binary_goldbach_from_prefix_and_quotient_shear_bisection
    {M_prefix s : ℕ} (hs1 : 1 ≤ s)
    (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_qs : ZeroSlackQuotientShearPeanoMarginAbove M_prefix s) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      ∃ p₁ p₂ : ℕ,
        p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₁ ≤ p₂ ∧ p₁ + p₂ = E := by
  refine dispatch_even_from_midpoint_closure h_prefix fun M hgt hres => ?_
  set W_s := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
  set q_next := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s
  set R_s := (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).filter
    (fun r => FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (M + r))
  set M_cof := (Finset.Icc q_next ((2 * M) / q_next)).filter (fun m => Nat.Coprime m W_s)
  have hmargin :
      (∑ m ∈ M_cof, (Operations.OMC.QuotientWaveShearCRT.quotientShearUpperFiber M R_s m).card) < R_s.card :=
    h_qs M hgt hres
  set R_s_prime := R_s.filter (fun r => Nat.Prime (M + r))
  set R_s_comp := R_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))
  have h_Rs_bounds : ∀ r ∈ R_s, 1 ≤ r ∧ r < M ∧ 2 ≤ M + r ∧ Nat.Prime (M - r) := by
    intro r hr
    have hr_sub := (Finset.mem_filter.mp hr).1
    obtain ⟨h2r, hp_lo, _, _⟩ :=
      limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime hr_sub
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_sub).1).1
    exact ⟨hr1, by linarith, by linarith, hp_lo⟩
  have hdisj_pc : Disjoint R_s_prime R_s_comp :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hunion_pc : R_s_prime ∪ R_s_comp = R_s := by
    ext r
    simp only [R_s_prime, R_s_comp, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      by_cases hp : Nat.Prime (M + r)
      · exact Or.inl ⟨hr, hp⟩
      · exact Or.inr ⟨hr, ⟨(h_Rs_bounds r hr).2.2.1, hp⟩⟩
  have hcard_pc : R_s_prime.card + R_s_comp.card = R_s.card := by
    rw [← Finset.card_union_of_disjoint hdisj_pc, hunion_pc]
  have hq_pr : Nat.Prime q_next :=
    (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
      (n := 2) hs1).2.1
  have hq_min : ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ W_s) → q_next ≤ p := fun p hp hnd =>
    FlickerWaveform.NumberLine_ObstructionDensity_Bisection.rough_prime_divisor_ge_q1 hs1
      (hp.coprime_iff_not_dvd.mpr hnd) hp (dvd_refl p)
  have hR_comp_rough : ∀ r ∈ R_s_comp, r ≤ M ∧ Nat.Coprime (M + r) W_s := by
    intro r hr_c
    obtain ⟨hr_s, hMr2, hnp⟩ := Finset.mem_filter.mp hr_c
    have hcoset := (Finset.mem_filter.mp hr_s).2
    have hcop :=
      ((FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
        (n := M + r) hs1).2.2.2 hMr2 hnp hcoset).1
    exact ⟨le_of_lt (h_Rs_bounds r hr_s).2.1, hcop⟩
  have h_obs :=
    (Operations.OMC.QuotientWaveShearCRT.obstructed_card_eq_quotientShear_sum_zero_slack
      (W_s := W_s) (q_next := q_next) (M := M) (b_hi := M) R_s_comp hq_pr.two_le hq_min hR_comp_rough).1
  have h_filt_idem :
      R_s_comp.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)) = R_s_comp :=
    Finset.filter_eq_self.mpr fun _ hr => (Finset.mem_filter.mp hr).2
  have h_fib_eq : ∀ m : ℕ,
      Operations.OMC.QuotientWaveShearCRT.quotientShearUpperFiber M R_s_comp m =
        Operations.OMC.QuotientWaveShearCRT.quotientShearUpperFiber M R_s m := by
    intro m
    ext r
    simp only [Operations.OMC.QuotientWaveShearCRT.quotientShearUpperFiber, R_s_comp, Finset.mem_filter]
    exact ⟨fun ⟨⟨hr, hc⟩, _, hm⟩ => ⟨hr, hc, hm⟩, fun ⟨hr, hc, hm⟩ => ⟨⟨hr, hc⟩, hc, hm⟩⟩
  have h2M_add : M + M = 2 * M := (two_mul M).symm
  rw [h_filt_idem, h2M_add] at h_obs
  change R_s_comp.card = ∑ m ∈ M_cof,
    (Operations.OMC.QuotientWaveShearCRT.quotientShearUpperFiber M R_s_comp m).card at h_obs
  rw [Finset.sum_congr rfl (fun m _ => by rw [h_fib_eq m])] at h_obs
  obtain ⟨r, hr_pr⟩ := Finset.card_pos.mp (show 0 < R_s_prime.card by linarith)
  obtain ⟨hr_s, hp_hi⟩ := Finset.mem_filter.mp hr_pr
  obtain ⟨_, hrM, _, hp_lo⟩ := h_Rs_bounds r hr_s
  obtain ⟨G, _, _⟩ :=
    limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius hrM hp_lo hp_hi
  exact ⟨G⟩

/-- **Uniform 6-Rail Binary Goldbach Capstone (`P_Lower` `4..26` + Prefix `14..M_prefix` + 5-Term MUR Recovery, pp. 44–45):** -/
theorem binary_goldbach_from_lowerPrefix_and_fiveTerm_mur_recovery
    {M_prefix : ℕ} (_hM_pref : 13 ≤ M_prefix)
    (h_mid_prefix : ∀ M : ℕ, 14 ≤ M → M ≤ M_prefix →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_mur5 : FiveTermMURMarginAbove M_prefix) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      ∃ p₁ p₂ : ℕ,
        p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₁ ≤ p₂ ∧ p₁ + p₂ = E := by
  intro E h4 hEven
  rcases le_or_gt E 26 with hle26 | hgt26
  · obtain ⟨p₁, p₂, _, hp1, hp2, hle, hsum⟩ :=
      ValidGoldbachEvenRules.lower_prime_prefix_closes_four_through_twentysix hEven h4 hle26
    exact ⟨p₁, p₂, hp1, hp2, hle, hsum⟩
  · have h28 : 28 ≤ E := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt26) with rfl | hgt27
      · exfalso; norm_num at hEven
      · exact Nat.succ_le_of_lt hgt27
    have h2M : 2 * (E / 2) = E := limits.EvenToMidpointRelationships.even_eq_two_mul_midpointOf hEven
    set M := E / 2
    have hM14 : 14 ≤ M := by linarith
    have hpair : Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
      rcases le_or_gt M M_prefix with hle | hgt
      · exact h_mid_prefix M hM14 hle
      · rcases ValidGoldbachEvenRules.goldbach_or_residualMidpoint (by linarith) with hgb | hres
        · exact hgb
        · obtain ⟨⟨L, hA, hG, _, _, h5⟩, _⟩ :=
            Operations.MUR.MURsummation.fiveTerm_and_twoTier_mur_ledger_conservation
              (by linarith) (Operations.MUR.MURsummation.mkFiveTermMURLedger M)
          have hG' : L.G_ge7 = ((Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M).filter (fun r =>
              (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
              (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card := by
            rw [hG]; congr 1; ext r; simp only [Finset.mem_filter]
          have hlt := h_mur5 M hgt hres L hA hG' h5
          have hpos : 0 < L.G_ge7 := by linarith
          rw [hG'] at hpos
          obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp hpos
          obtain ⟨hr_adm, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hr_mem
          have hr_lt6 : r < M - 6 := Finset.mem_range.mp (Finset.mem_filter.mp hr_adm).1
          have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
          obtain ⟨G, _, _⟩ :=
            limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius
              (by linarith) hp_lo hp_hi
          exact ⟨G⟩
    rw [h2M] at hpair
    obtain ⟨G⟩ := hpair
    exact ⟨G.p₁, G.p₂, G.hp₁, G.hp₂, G.h_le, G.h_sum⟩

private theorem nonUnit13_erase_PA_eq_comp_list :
    Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A =
      ([.P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
        .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] :
          List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14).toFinset := by
  ext sp
  unfold Operations.MUR.MURsummation.nonUnitExactSpecies13
    Operations.MUR.MURsummation.allExactSpecies14
  cases sp <;> simp

/-- **4th Direct FTDM / `M_E` Selector Deconstruction Capstone (`v1.5.5` Carrier Continuity Lock):** -/
theorem binary_goldbach_from_ftdm_flicker_selector_deconstruction
    {A W M_prefix : ℕ} (hA : 1 ≤ A) (hW : 0 < W)
    (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_sel : FTDMFlickerSelectorMarginAbove A M_prefix) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      ∃ p₁ p₂ : ℕ,
        p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        p₁ ≤ p₂ ∧ p₁ + p₂ = E := by
  refine dispatch_even_from_midpoint_closure h_prefix fun M hgt hres => ?_
  have hM3 : 3 ≤ M := le_trans (by norm_num : 3 ≤ 4) hres.1
  have hquota := (FlickerWaveform.ExactSpeciesBridge.mirrored_goldbach_reflected_quota_and_catalan_iff hM3).1
  rw [← nonUnit13_erase_PA_eq_comp_list] at hquota
  have hlt := h_sel M hgt hres
  dsimp only at hlt
  have hsum_eq :
      (∑ sp ∈ Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A,
        (((Finset.Icc 3 M).filter Nat.Prime).filter
          (fun p => ((buildGoldbachModulatedCarrier A 1 M Nat.one_pos).pairSampleAt (M - p)).2.species14 = sp)).card) =
      ∑ sp ∈ Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A,
        (FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket sp M).card :=
    Finset.sum_congr rfl fun sp _ => by
      rw [reflectedBucket_eq_modulated_carrier_bucket hA Nat.one_pos sp]
  rw [hsum_eq] at hlt
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (show 0 < (FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket .P_A M).card by linarith)
  unfold FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket at hp_mem
  obtain ⟨hp_filt, hsp_mir⟩ := Finset.mem_filter.mp hp_mem
  obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp_filt
  obtain ⟨hp3, hpM⟩ := Finset.mem_Icc.mp hp_icc
  have hp_lt_M : p < M := lt_of_le_of_ne hpM fun heq => hres.2.1 (heq ▸ hp_pr)
  set r := M - p
  have hr_lt : r < M := by linarith [Nat.sub_add_cancel hpM]
  have hlo_eq : M - r = p := Nat.sub_sub_self hpM
  have hhi_eq : M + r = 2 * M - p := by
    have hs := Nat.sub_add_cancel hpM
    exact (Nat.sub_eq_of_eq_add (by linarith)).symm
  have hlo2 : 2 ≤ M - r := by rw [hlo_eq]; linarith
  have hmir2 : 2 ≤ M + r := by linarith
  have hs_lo := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := A) hA hlo2).2.2.2.2.2.2.2.2.2.1
  have hs_hi := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := A) hA hmir2).2.2.2.2.2.2.2.2.2.1
  have hpa_lo : ((buildGoldbachModulatedCarrier A W M hW).pairSampleAt r).1.species14 = .P_A :=
    hs_lo.1.mpr (hlo_eq.symm ▸ hp_pr)
  have hpa_hi : ((buildGoldbachModulatedCarrier A W M hW).pairSampleAt r).2.species14 = .P_A := by
    change (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A (M + r)).species14 = .P_A
    rw [hs_hi.2.1, hhi_eq]
    exact hsp_mir
  obtain ⟨G, _, _⟩ := goldbachPrimePair_of_ftdm_modulated_carrier hA hW hr_lt hlo2 ⟨hpa_lo, hpa_hi⟩
  exact ⟨G⟩

/-- **`v1.7.0` Repair 5a: Wave-Activation Witness Directly Certifies Positive `M_E` `.P_A` Coefficient, Strict Composite Quota Margin & `GoldbachPrimePair`:** -/
theorem ftdm_selector_margin_of_midpointWaveActivation
    {A W M : ℕ} (hA : 1 ≤ A) (hW : 0 < W) (hM : 3 ≤ M)
    (act : limits.EvenToMidpointRelationships.MidpointWaveActivationWitness M) :
    let S_comp := Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A
    let C := buildGoldbachModulatedCarrier A W M hW
    0 < ((C.flickerPoly.eval 1).coeff (FlickerWaveform.ExactSpeciesBridge.fiveMarkerDeg 1 0 0 0 0)) ∧
    (∑ sp ∈ S_comp, (FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket sp M).card) <
      ((Finset.Icc 3 M).filter Nat.Prime).card ∧
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  dsimp only
  obtain ⟨p, _, hp_pr, hq_pr, hp3, hpM, hMq, hsum⟩ :=
    limits.EvenToMidpointRelationships.midpointWaveActivation_recovers_prime_pair act
  have hmir_eq : 2 * M - p = act.q_next := Nat.sub_eq_of_eq_add (by linarith)
  have hp_in_bucket : p ∈ FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket .P_A M := by
    unfold FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpM⟩, hp_pr⟩, ?_⟩
    rw [hmir_eq]
    exact (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime
      (le_trans (by norm_num : 2 ≤ 3) act.hq_ge3)).mpr hq_pr
  have hcard_pos : 0 < (FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket .P_A M).card :=
    Finset.card_pos.mpr ⟨p, hp_in_bucket⟩
  have hpoly := (FlickerWaveform.ExactSpeciesBridge.mirroredGoldbachFlickerPoly_eval_one_PA_and_total A M).1
  have hquota := (FlickerWaveform.ExactSpeciesBridge.mirrored_goldbach_reflected_quota_and_catalan_iff hM).1
  rw [← nonUnit13_erase_PA_eq_comp_list] at hquota
  refine ⟨?_, by linarith, ⟨{
    p₁ := p, p₂ := act.q_next, hp₁ := hp_pr, hp₂ := hq_pr,
    h_le := le_trans hpM hMq, h_sum := hsum }⟩⟩
  rw [buildGoldbachModulatedCarrier_flickerPoly_eq hA hW, hpoly]
  exact_mod_cast hcard_pos

/-- **`v1.7.0` Repair 5a: Binary Goldbach Capstone from Prefix + `MidpointWaveActivationAbove` via FTDM Selector Bridge:** -/
theorem binary_goldbach_from_wave_activation_and_ftdm_selector
    {A W M_prefix : ℕ} (hA : 1 ≤ A) (hW : 0 < W)
    (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_act : MidpointWaveActivationAbove M_prefix) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  have hsel : FTDMFlickerSelectorMarginAbove A M_prefix := by
    intro M hgt hres
    obtain ⟨act⟩ := h_act M hgt hres
    have h_mag := (ftdm_selector_margin_of_midpointWaveActivation hA hW
      (le_trans (by norm_num : 3 ≤ 4) hres.1) act).2.1
    dsimp only at h_mag ⊢
    have hsum_eq :
        (∑ sp ∈ Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A,
          (((Finset.Icc 3 M).filter Nat.Prime).filter
            (fun p => ((buildGoldbachModulatedCarrier A 1 M Nat.one_pos).pairSampleAt (M - p)).2.species14 = sp)).card) =
        ∑ sp ∈ Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A,
          (FlickerWaveform.ExactSpeciesBridge.primeConditionedReflectedBucket sp M).card :=
      Finset.sum_congr rfl fun sp _ => by
        rw [reflectedBucket_eq_modulated_carrier_bucket hA Nat.one_pos sp]
    rw [hsum_eq]
    exact h_mag
  intro E h4 hEven
  obtain ⟨p₁, p₂, hp1, hp2, hle, hsum⟩ :=
    binary_goldbach_from_ftdm_flicker_selector_deconstruction hA hW h_prefix hsel E h4 hEven
  exact ⟨{ p₁ := p₁, p₂ := p₂, hp₁ := hp1, hp₂ := hp2, h_le := hle, h_sum := hsum }⟩

/-- **`v1.7.0` Repair 5a: Single-Premise Binary Goldbach Capstone above Constructive `30,030` Prefix (`E ≤ 60,060` Unconditional):** -/
theorem binary_goldbach_from_constructive_base_and_wave_activation
    (h_act : MidpointWaveActivationAbove 30030) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  refine binary_goldbach_from_wave_activation_and_ftdm_selector (A := 1) (W := 1) le_rfl Nat.one_pos ?_ h_act
  intro M h2 h30030
  rcases eq_or_lt_of_le h2 with rfl | hgt2
  · exact ValidGoldbachEvenRules.goldbach_four
  · exact OtherLocalLawsAndLimits.constructive_small_prefix_goldbach_closure
      (Nat.succ_le_of_lt hgt2) h30030

end
end ExactFlickerTheorem.Goldbach.ExactFlickerGeneralizedGoldbachBinary
