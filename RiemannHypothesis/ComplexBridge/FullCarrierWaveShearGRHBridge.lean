module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge
public import RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge

@[expose] public section

open Complex
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor (omegaQuarterTurnRotor)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (sqExp)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec smallOmega)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge
  (mkTDMBurauWaveShearWitness mkTDMBurauWaveShearWitness_spec)
open ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
  (primorialProdNat smallOmega_le_of_lt_primorial_succ LPFGPFHistoryAccounting
   readLPFGPFHistoryAccounting lpfGPFHistoryAccounting_conservation
   historySurplus_eq_zero_iff_no_alt_history)
open ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules (historySurplus)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (mobiusUnitDiskU mobiusUnitInversion_criticalLine_iff_unitCircle)
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  (lighthouseCoprimeSlots)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  (parityThetaKernel)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  (signedLighthouseWaveBlock signedLighthouseWaveBlock_summable_of_pos_re)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (RiemannHypothesisTarget GeneralizedRiemannHypothesisTarget
   completedXiAbsorber_nonzero_on_real_critical_interval)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge
  (grh_bilateral_zero_excluded_of_strict_spine_margin)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
  (gaussIntToComplex_omegaQuarterTurnRotor quarter_turn_euler_factor_identity
   bisected_anchor_dft_orthogonality)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge
  (evalComplexWaveSetPoly complexPulseGridFlicker_eq_complexQuotientZoneFlicker
   signedFlickerThetaPartialSum signedFlickerThetaPartialSum_tendsto_ofmSignedThetaWave)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
  (deterministicPseudoSpeciesBundle complexLocalPseudoSpeciesBundle_nine_sum_eq_total)
open ExactFlickerTheorem.FlickerWaveform.SignedExactFlicker
  (signedPulseGridFlickerPoly signedQuotientZoneFlickerPoly)

/-!
# Module `#159` — `RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge`

Quarantined Stage 10 (`ComplexBridge`, `quarantined_rc = true`) end-to-end 11-pillar Stage 10 entry:
1. Full-carrier Wave-Shear character lift `WaveShearCharCarrier A d` preserving
   `(t_wave, r_slot, u_cof, rem)` and `#155` LPF/GPF/`historySurplus` (zero 1D residue collapse);
2. Anchored Prefix/Tail bisection (`[1, A)` frozen verbatim + Wave Tails `⨆_{t=1}^T [tA, (t+1)A)`)
   paired with `#148` zero-phase-leakage DFT orthogonality on every Wave Tail block;
3. Unified `#148` quarter-turn + `#158` deterministic `PseudoSpecies9` + `#085` unit-disk RH/GRH
   equivalences and concrete `WaveShearCharCarrier` anchored-Spine + Wave-Tail `Err` zero exclusion.
-/

-- ============================================================================
-- SECTION 1: FULL-CARRIER WAVE-SHEAR CHARACTER LIFT & ANCHORED BISECTION
-- ============================================================================

/-- Character periodic mod `d` lifted onto full `(A, d)` Wave-Shear Quotient Witnesses (`#013`). -/
structure WaveShearCharCarrier (A d : ℕ) where
  hA : 1 ≤ A
  hd : 1 ≤ d
  chi : ℤ → ℂ
  h_periodic : ∀ x : ℤ, chi (x + (d : ℤ)) = chi x

def WaveShearCharCarrier.evalOnWitness {A d : ℕ} (C : WaveShearCharCarrier A d)
    (W : WaveShearQuotientWitness) : ℂ :=
  C.chi (W.rem : ℤ)

private theorem periodic_mul_add {d : ℕ} (chi : ℤ → ℂ) (hper : ∀ x : ℤ, chi (x + (d : ℤ)) = chi x)
    (u r : ℕ) : chi ((d * u + r : ℕ) : ℤ) = chi (r : ℤ) := by
  induction u with
  | zero => simp
  | succ k ih =>
    have hstep : ((d * (k + 1) + r : ℕ) : ℤ) = ((d * k + r : ℕ) : ℤ) + (d : ℤ) := by
      push_cast; ring
    rw [hstep, hper, ih]

/-- **Full-Carrier Wave-Shear Character Compatibility (Zero 1D Residue Collapse):**
    Evaluates `C.chi` losslessly on `(t_wave, r_slot, u_cof, rem)` while retaining exact
    `A * t_wave + r_slot = d * u_cof + rem` and `#155` `LPFGPFHistoryAccounting`. -/
theorem waveShearCharCarrier_eval_eq_cardinal {A d : ℕ} (C : WaveShearCharCarrier A d) (n : ℕ) :
    let W := mkTDMBurauWaveShearWitness A C.hA d C.hd n
    let H := readLPFGPFHistoryAccounting n
    C.chi (W.cardinal : ℤ) = C.evalOnWitness W ∧
    A * W.t_wave + W.r_slot = d * W.u_cof + W.rem ∧
    (2 ≤ n → H.lpf * H.lpfCof = n ∧ H.gpf * H.gpfCof = n) := by
  dsimp only
  set W := mkTDMBurauWaveShearWitness A C.hA d C.hd n
  have hspec := mkTDMBurauWaveShearWitness_spec C.hA C.hd n
  have hcard_eq : W.cardinal = d * W.u_cof + W.rem := by
    change W.A * W.t_wave + W.r_slot = W.d * W.u_cof + W.rem
    exact W.h_grid_eq
  refine ⟨?_, W.h_grid_eq, fun hn2 => ?_⟩
  · unfold WaveShearCharCarrier.evalOnWitness
    rw [hcard_eq]
    exact periodic_mul_add C.chi C.h_periodic W.u_cof W.rem
  · exact ⟨(lpfGPFHistoryAccounting_conservation hn2).1,
      (lpfGPFHistoryAccounting_conservation hn2).2.1⟩

/-- Anchored Wave-0 frozen prefix sum `∑_{r ∈ [1, A)} f(r)`. -/
noncomputable def anchoredWavePrefixSum (A : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.Ico 1 A, f r

/-- Anchored Wave-Tail sum `∑_{t=1}^T ∑_{r=0}^{A-1} f(A*t + r)` (`⨆_{t≥1} [tA, (t+1)A)`). -/
noncomputable def anchoredWaveTailSum (A T : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ t ∈ Finset.Ico 1 (T + 1), ∑ r ∈ Finset.range A, f (A * t + r)

/-- **Anchored Prefix/Tail Bisection Identity (Wave-0 Frozen, Zero Reset):** -/
theorem anchored_prefix_tail_bisection_exact {A T : ℕ} (hA : 1 ≤ A) (f : ℕ → ℂ) :
    anchoredWavePrefixSum A f + anchoredWaveTailSum A T f =
      ∑ n ∈ Finset.Ico 1 (A * (T + 1)), f n := by
  induction T with
  | zero =>
    unfold anchoredWavePrefixSum anchoredWaveTailSum
    simp
  | succ k ih =>
    have htail_step :
        anchoredWaveTailSum A (k + 1) f =
          anchoredWaveTailSum A k f + ∑ r ∈ Finset.range A, f (A * (k + 1) + r) := by
      unfold anchoredWaveTailSum
      have hsub : 1 ≤ k + 1 := Nat.succ_pos k
      have hle : k + 1 ≤ k + 2 := Nat.le_succ (k + 1)
      rw [← Finset.sum_Ico_consecutive (fun t => ∑ r ∈ Finset.range A, f (A * t + r)) hsub hle]
      congr 1
      have hs : Finset.Ico (k + 1) (k + 2) = {k + 1} := Nat.Ico_succ_singleton (k + 1)
      rw [hs, Finset.sum_singleton]
    have hblock_bij :
        (∑ r ∈ Finset.range A, f (A * (k + 1) + r)) =
          ∑ n ∈ Finset.Ico (A * (k + 1)) (A * (k + 2)), f n := by
      refine Finset.sum_bij (fun r _ => A * (k + 1) + r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        have hr_lt := Finset.mem_range.mp hr
        refine Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩
        rw [show A * (k + 2) = A * (k + 1) + A by ring]
        exact Nat.add_lt_add_left hr_lt _
      · intro r₁ _ r₂ _ h
        exact Nat.add_left_cancel h
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
        refine ⟨n - A * (k + 1), Finset.mem_range.mpr ?_, Nat.add_sub_cancel' hlo⟩
        have hhi' : n < A * (k + 1) + A := by
          rw [show A * (k + 1) + A = A * (k + 2) by ring]; exact hhi
        exact Nat.sub_lt_left_of_lt_add hlo hhi'
    have h1_le : 1 ≤ A * (k + 1) := Nat.mul_pos hA (Nat.succ_pos k)
    have hle_next : A * (k + 1) ≤ A * (k + 2) := Nat.mul_le_mul_left A (Nat.le_succ _)
    rw [htail_step, ← add_assoc, ih, hblock_bij,
      Finset.sum_Ico_consecutive f h1_le hle_next]

/-- **Anchored Wave-Tail Zero-Phase-Leakage DFT Orthogonality (`#148` on Wave Tails):** -/
theorem anchored_waveTail_dft_zero_phase_leakage {A d : ℕ} (hd2 : 2 ≤ d) (hdvd : d ∣ A) (T : ℕ) :
    let w : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))
    anchoredWaveTailSum A T (fun n => w ^ n) = 0 := by
  dsimp only
  obtain ⟨hwA, _, hsum⟩ := bisected_anchor_dft_orthogonality hd2 hdvd
  unfold anchoredWaveTailSum
  refine Finset.sum_eq_zero fun t _ => ?_
  have hrew :
      (∑ r ∈ Finset.range A,
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ (A * t + r)) =
      (∑ r ∈ Finset.range A,
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_mul, hwA, one_pow, one_mul]
  rw [hrew, hsum]

-- ============================================================================
-- SECTION 2: 11-PILLAR STAGE 10 BRIDGE INTO `#123` RH/GRH & `#085` UNIT DISK
-- ============================================================================

/-- **Quarter-Turn × Deterministic All-9 PseudoSpecies × Primorial `ω`/History Compat (`ESB-03`):** -/
theorem quarterTurn_and_pseudoSpecies_carrier_compat
    (cut : ℕ) (phase : ℕ → ℂ) {s : ℂ} (B_max m n k : ℕ)
    (h_unit : ∀ p ∈ derivedGeneratorFinset cut, ‖phase p‖ ≤ 1) (hs : 0 < s.re)
    (hn : 1 ≤ n) (hlt : n < primorialProdNat (k + 1)) :
    let B := deterministicPseudoSpeciesBundle cut phase s B_max
    Complex.normSq (Topologies.ComplexExtensionTopology.gaussIntToComplex (omegaQuarterTurnRotor m)) = 1 ∧
    B.psUnit + B.psPA + B.psPB + B.psSQ + B.psC +
      B.psPSQ + B.psPC + B.psSQC + B.psPSQC = B.totalEuler ∧
    B.totalEuler = ∏ p ∈ derivedGeneratorFinset cut, (1 - phase p * (p : ℂ) ^ (-s))⁻¹ ∧
    smallOmega n ≤ k ∧
    (historySurplus n = 0 ↔ ∀ p ∈ primeSupportFinset n, sqExp (eDepthExec n p) ≤ 1) := by
  have hrot := gaussIntToComplex_omegaQuarterTurnRotor m
  have hps := complexLocalPseudoSpeciesBundle_nine_sum_eq_total (derivedGeneratorFinset cut) phase
    B_max (fun p hp => (mem_derivedGeneratorFinset_iff_prime.mp hp).2) h_unit hs
  exact ⟨hrot.2.1, hps.1, hps.2, smallOmega_le_of_lt_primorial_succ hn hlt,
    historySurplus_eq_zero_iff_no_alt_history hn⟩

/-- **Classical `RiemannHypothesisTarget` ↔ `#085` Möbius Unit-Circle Criterion:** -/
theorem riemannHypothesisTarget_iff_unitDisk_zeroFree :
    RiemannHypothesisTarget ↔
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 →
        Complex.normSq (mobiusUnitDiskU s) = 1 := by
  refine ⟨fun h s hz h0 h1 => ?_, fun h s hz h0 h1 => ?_⟩
  · have hs0 : s ≠ 0 := fun he => by rw [he, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.1.mpr (h s hz h0 h1)
  · have hs0 : s ≠ 0 := fun he => by rw [he, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.1.mp (h s hz h0 h1)

/-- **Full `GeneralizedRiemannHypothesisTarget` ↔ `#085` Möbius Unit-Circle Criterion:** -/
theorem generalizedRiemannHypothesisTarget_iff_unitDisk_zeroFree :
    GeneralizedRiemannHypothesisTarget ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
          Complex.normSq (mobiusUnitDiskU s) = 1 := by
  refine ⟨fun h N _ χ s hz h0 h1 => ?_, fun h N _ χ s hz h0 h1 => ?_⟩
  · have hs0 : s ≠ 0 := fun he => by rw [he, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.1.mpr (h N χ s hz h0 h1)
  · have hs0 : s ≠ 0 := fun he => by rw [he, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.1.mp (h N χ s hz h0 h1)

/-- Concrete Wave-Shear infinite Lighthouse Dirichlet sum `∑_{j ≥ 1} signedLighthouseWaveBlock A j χ s`. -/
noncomputable def waveShearSignedTotal (A : ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ :=
  ∑' j : ℕ, signedLighthouseWaveBlock A (j + 1) χ s

/-- Concrete anchored finite-prefix Wave-Shear Spine (`j = 1 .. J`). -/
noncomputable def waveShearSignedSpine (A : ℕ) (χ : ℕ → ℤ) (J : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, signedLighthouseWaveBlock A (j + 1) χ s

/-- Concrete convergent Wave-Tail error (`j ≥ J + 1`). -/
noncomputable def waveShearSignedErr (A : ℕ) (χ : ℕ → ℤ) (J : ℕ) (s : ℂ) : ℂ :=
  ∑' j : ℕ, signedLighthouseWaveBlock A (J + j + 1) χ s

/-- Concrete bilateral Wave-Shear Spine product on `s = 1/2 + z`. -/
noncomputable def waveShearBilateralSpine (A : ℕ) (χ₁ χ₂ : ℕ → ℤ) (J : ℕ) (z : ℂ) : ℂ :=
  waveShearSignedSpine A χ₁ J ((1 / 2 : ℂ) + z) *
    waveShearSignedSpine A χ₂ J ((1 / 2 : ℂ) + z)

/-- Concrete bilateral Wave-Tail error remainder on `s = 1/2 + z`. -/
noncomputable def waveShearBilateralErr (A : ℕ) (χ₁ χ₂ : ℕ → ℤ) (J : ℕ) (z : ℂ) : ℂ :=
  waveShearSignedSpine A χ₁ J ((1 / 2 : ℂ) + z) * waveShearSignedErr A χ₂ J ((1 / 2 : ℂ) + z) +
  waveShearSignedErr A χ₁ J ((1 / 2 : ℂ) + z) * waveShearSignedSpine A χ₂ J ((1 / 2 : ℂ) + z) +
  waveShearSignedErr A χ₁ J ((1 / 2 : ℂ) + z) * waveShearSignedErr A χ₂ J ((1 / 2 : ℂ) + z)

private theorem waveShearCharCarrier_eval_div
    {A d : ℕ} (hdvd : d ∣ A) (C : WaveShearCharCarrier A d) (χ : ℕ → ℤ)
    (hC : ∀ u : ℕ, C.chi (u : ℤ) = (χ u : ℂ)) (j u : ℕ) :
    C.evalOnWitness (mkTDMBurauWaveShearWitness A C.hA d C.hd (j * A + u)) = (χ u : ℂ) := by
  have hev := (waveShearCharCarrier_eval_eq_cardinal C (j * A + u)).1
  have hcard : (mkTDMBurauWaveShearWitness A C.hA d C.hd (j * A + u)).cardinal = j * A + u :=
    (mkTDMBurauWaveShearWitness_spec C.hA C.hd (j * A + u)).1
  rw [← hev, hcard]
  obtain ⟨qA, rfl⟩ := hdvd
  have hrew : j * (d * qA) + u = d * (j * qA) + u := by ring
  rw [hrew, periodic_mul_add C.chi C.h_periodic (j * qA) u, hC u]

/-- **Concrete Wave-Shear Bilateral Zero-Exclusion, Wave-Tail Decomposition & Theta Limit (`ESB-01`):**
    Instantiates `Spine` and `Err` directly from `WaveShearCharCarrier` anchored Wave-Blocks
    (`waveShearBilateralSpine` + `waveShearBilateralErr`), proves the exact decomposition
    identity, deduces bilateral zero exclusion from strict spine dominance via `#145`, and
    links `#157`'s ExactFlicker limit directly into `#122` / `#123`. -/
theorem fullCarrier_bilateral_zero_exclusion_and_xi_siegel_free
    {A d J : ℕ} (hA3 : 3 ≤ A) (hdvd : d ∣ A)
    (C₁ C₂ : WaveShearCharCarrier A d) (χ₁ χ₂ : ℕ → ℤ)
    (hC₁ : ∀ u : ℕ, C₁.chi (u : ℤ) = (χ₁ u : ℂ))
    (hC₂ : ∀ u : ℕ, C₂.chi (u : ℤ) = (χ₂ u : ℂ))
    (h_anti₁ : ∀ u ∈ lighthouseCoprimeSlots A, χ₁ (A - u) = -χ₁ u)
    (h_anti₂ : ∀ u ∈ lighthouseCoprimeSlots A, χ₂ (A - u) = -χ₂ u)
    (z : ℂ) (hz_pos : 0 < ((1 / 2 : ℂ) + z).re)
    (h_strict : ‖waveShearBilateralErr A χ₁ χ₂ J z‖ < ‖waveShearBilateralSpine A χ₁ χ₂ J z‖)
    {σ t : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) (ht : 0 < t) :
    (∀ j u : ℕ, u ∈ lighthouseCoprimeSlots A →
      C₁.evalOnWitness (mkTDMBurauWaveShearWitness A C₁.hA d C₁.hd (j * A + u)) = (χ₁ u : ℂ) ∧
      C₂.evalOnWitness (mkTDMBurauWaveShearWitness A C₂.hA d C₂.hd (j * A + u)) = (χ₂ u : ℂ)) ∧
    waveShearSignedTotal A χ₁ ((1 / 2 : ℂ) + z) *
        waveShearSignedTotal A χ₂ ((1 / 2 : ℂ) + z) =
      waveShearBilateralSpine A χ₁ χ₂ J z + waveShearBilateralErr A χ₁ χ₂ J z ∧
    waveShearSignedTotal A χ₁ ((1 / 2 : ℂ) + z) ≠ 0 ∧
    waveShearSignedTotal A χ₂ ((1 / 2 : ℂ) + z) ≠ 0 ∧
    Filter.Tendsto (fun N : ℕ => signedFlickerThetaPartialSum 1 (fun _ => 1) N t 0)
      Filter.atTop (nhds (parityThetaKernel 1 (fun _ => 1) .even0 t)) ∧
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hs₁ : Summable (fun j : ℕ => signedLighthouseWaveBlock A (j + 1) χ₁ ((1 / 2 : ℂ) + z)) :=
    (signedLighthouseWaveBlock_summable_of_pos_re hA3 h_anti₁ hz_pos).of_norm
  have hs₂ : Summable (fun j : ℕ => signedLighthouseWaveBlock A (j + 1) χ₂ ((1 / 2 : ℂ) + z)) :=
    (signedLighthouseWaveBlock_summable_of_pos_re hA3 h_anti₂ hz_pos).of_norm
  have hsp₁ : waveShearSignedTotal A χ₁ ((1 / 2 : ℂ) + z) =
      waveShearSignedSpine A χ₁ J ((1 / 2 : ℂ) + z) +
        waveShearSignedErr A χ₁ J ((1 / 2 : ℂ) + z) := by
    unfold waveShearSignedTotal waveShearSignedSpine waveShearSignedErr
    refine (hs₁.sum_add_tsum_nat_add J).symm.trans ?_
    congr 1
    refine tsum_congr fun j => ?_
    congr 1; ring
  have hsp₂ : waveShearSignedTotal A χ₂ ((1 / 2 : ℂ) + z) =
      waveShearSignedSpine A χ₂ J ((1 / 2 : ℂ) + z) +
        waveShearSignedErr A χ₂ J ((1 / 2 : ℂ) + z) := by
    unfold waveShearSignedTotal waveShearSignedSpine waveShearSignedErr
    refine (hs₂.sum_add_tsum_nat_add J).symm.trans ?_
    congr 1
    refine tsum_congr fun j => ?_
    congr 1; ring
  have h_decomp :
      waveShearSignedTotal A χ₁ ((1 / 2 : ℂ) + z) *
        waveShearSignedTotal A χ₂ ((1 / 2 : ℂ) + z) =
      waveShearBilateralSpine A χ₁ χ₂ J z + waveShearBilateralErr A χ₁ χ₂ J z := by
    rw [hsp₁, hsp₂]
    unfold waveShearBilateralSpine waveShearBilateralErr
    ring
  obtain ⟨hnz₁, hnz₂⟩ := grh_bilateral_zero_excluded_of_strict_spine_margin
    (fun w => waveShearSignedTotal A χ₁ ((1 / 2 : ℂ) + w))
    (fun w => waveShearSignedTotal A χ₂ ((1 / 2 : ℂ) + w))
    (fun _ => waveShearBilateralSpine A χ₁ χ₂ J z)
    (fun _ => waveShearBilateralErr A χ₁ χ₂ J z)
    z h_decomp h_strict
  have hth := (signedFlickerThetaPartialSum_tendsto_ofmSignedThetaWave
    (q := 1) le_rfl (χ := fun _ => 1) ht 0 ⟨1, fun _ => by norm_num⟩).2.1
  have hxi := completedXiAbsorber_nonzero_on_real_critical_interval hσ_lo hσ_hi
  exact ⟨fun j u _ => ⟨waveShearCharCarrier_eval_div hdvd C₁ χ₁ hC₁ j u,
      waveShearCharCarrier_eval_div hdvd C₂ χ₂ hC₂ j u⟩,
    h_decomp, hnz₁, hnz₂, hth, hxi⟩

end

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge
