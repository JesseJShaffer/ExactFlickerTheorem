module

public import Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
public import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
public import Goldbach.Research.PairedContinuation.ExactSpeciesKFlexpAndCardanoBandUnificationBridge
public import Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge
public import Goldbach.Research.PairedContinuation.ThreeLayerDiscrepancyAndGrowingSelbergBridge
public import Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CardanoToroidalDihedralQuarticTurnoverBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff factorialExec_pos_and_dvd primorialUpTo_pos)
open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge (endpointSumFromTo)
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse (primorialLighthouse factorialLighthouse primorialLighthouse_dvd_factorialLighthouse)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (pn1BilateralClockCoset)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic (signedOMCComplement bangZeroOMCComplement unitCircleRotor)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt gaussConj gaussNormSq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (sHat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge (kFlexp)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore (omcLowerPrimes omcWitnessPA omcMissSet lpfOwnerSlice)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
  (factorialAnchorGamma factorialWaveBivariatePoly transportedLowerRootZ transportedUpperRootZ
   pn1_v9_opposing_flicker_roots_mod_sum_and_bilateral_coset pn1_gamma_residue_class_wave_slice_conservation)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
  (goldbach_quartic_cofactor_omega_le_three goldbach_quartic_middle_divisors_card_le_three goldbach_depth1_deficit_and_depth3_finset_sum)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactSpeciesKFlexpAndCardanoBandUnificationBridge
  (semiprime_unique_centered_odd_band_bijection folded_square_and_cubic_secant_address_identity
   triprime_cardano_discriminant_strict_pos quadruple_ferrari_resolvent_eq_three_middle_pairs
   omc5iBER_dihedral_composition_eq_even_step carryW grid013_carry_two_cocycle_identity
   lemniscate_divisor_swap_fixed_iff_square divisorSwap gauss_dihedral_d4_order_eight_relations)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge
  (FourQuadrantSignedGrid fourQuadRecon fourQuadFlip fourQuadSeamDown fourQuadSeamUp toSignedGridCoordOfFourQuad
   fourQuad_diagonal_bangZero_flip_involutive fourQuad_toroidal_seam_duality fourQuad_recon_eq_iff_seam_equiv
   octantSignTriple octantParity octantMul octantXFlip pairedImagLift evenParityOctants oddParityOctants allEightOctants
   octant_eight_v4_coset_partition eightOctant_real_vs_paired_imaginary_lift eisenAdd eisenMul eisenUnit
   IntQuat qI qJ qK quatNormSq intQuat_mul_assoc_and_normSq threeFactor_cubic_closure_split_discrete)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ThreeLayerDiscrepancyAndGrowingSelbergBridge
  (odd_prime_zero_persistence_step_two goldbach_stepTwo_zeroPersistence_conservation)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
  (omcQSUpperSlice omc_six_card_and_zero_slack_lpf_gpf_partition r8_1_guard_gb2_disjoint_vs_raw_strike
   odd_factor_coordinates r3_second_composite_universal_ceilings phiShEval
   phiShEval_six_cardinalities_and_quadrants step2_upper_coprime_zero_persistence step2_window_delta_balance)

/-!
# `25-M2b` — Cardano, Toroidal `!0` / `V_4`, Dihedral `E ↦ E + 2` & Quartic Turnover Bridge (`V3-GB-02`)
Pure discrete `ℕ / ℤ` bridge (`LAW-4` & `LAW-5` clean: zero continuous imports, constructive):
(1) `23-M2` quartic `Ω(u) ≤ 3`, middle-divisor bound `k(u) ≤ 3`, & `W - L₁ = S + R + 2 T` recovery;
(2) `24-M4` Cardano `27 a = S³ - 3 S Δ₂ + Δ₃`, Ferrari `S_4 / V_4 ≅ S_3` resolvent positivity, & `kFlexp` odd-band duality;
(3) `24-M5` 4-Quadrant `!0` zero-carry seam invariance, `#013` carry 2-cocycle, & 8-Octant `V_4` (`(-X, Y, Z)`) chiral closure;
(4) `5iBER` dihedral `E ↦ E + 2` zero-persistence (`gcd(E - a, E + 2 - a) = 1`), `ΔW = (Rel - Blk) + (Ent_W - Ext_W)`
    (`23-M4`/`M7`), LPF owner release, & `25-M2a` `Γ_N = N! / N#` residue-class conservation.
-/

private theorem not_dvd_factorial_of_lt' {n q : ℕ} (hq : Nat.Prime q) (hlt : n < q) : ¬ (q ∣ factorialLighthouse n) := by
  induction n with
  | zero => exact hq.not_dvd_one
  | succ n ih =>
    intro hdvd; rcases hq.dvd_mul.mp hdvd with h | h
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos n) h) (not_le_of_gt hlt)
    · exact ih (Nat.lt_of_succ_lt hlt) h

-- SECTION 1: QUARTIC `Ω(u) ≤ 3`, DEPTH-1/3 DEFICIT, CARDANO & FERRARI UNIFICATION (`23-M2` + `24-M4`)

/-- **Quartic Cofactor `Ω(u) ≤ 3`, Middle-Divisor Bound & Depth-1/3 Deficit Recovery (`23-M2`).** -/
theorem quartic_cofactor_middle_depth_deficit_and_recovery
    {U P_mid : Finset ℕ} {E y : ℕ} (isSemi : ℕ → Bool)
    (hP : ∀ p ∈ P_mid, Nat.Prime p) (hmin : ∀ p ∈ P_mid, y ≤ p)
    (hU : ∀ u ∈ U, 0 < u ∧ u < E ∧ ∀ p : ℕ, Nat.Prime p → p ∣ u → y ≤ p) (hEy : E ≤ y ^ 4) :
    let k : ℕ → ℕ := fun u => (P_mid.filter (fun p => p ∣ u)).card
    let W : ℤ := ((U.filter (fun u => k u = 0)).card : ℤ); let L₁ : ℤ := (U.card : ℤ) - ∑ u ∈ U, (k u : ℤ)
    let S : ℤ := ((U.filter (fun u => k u = 2 ∧ isSemi u = true)).card : ℤ)
    let R : ℤ := ((U.filter (fun u => k u = 2 ∧ isSemi u = false)).card : ℤ)
    let T : ℤ := ((U.filter (fun u => k u = 3)).card : ℤ)
    let W₃ : ℤ := ∑ u ∈ U, (1 - (k u : ℤ) + (Nat.choose (k u) 2 : ℤ) - (Nat.choose (k u) 3 : ℤ))
    (∀ u ∈ U, u.primeFactorsList.length ≤ 3 ∧ k u ≤ 3) ∧ L₁ ≤ W ∧ W - L₁ = S + R + 2 * T ∧ W₃ = W := by
  dsimp only
  have hbound : ∀ u ∈ U, u.primeFactorsList.length ≤ 3 ∧ (P_mid.filter (fun p => p ∣ u)).card ≤ 3 := fun u hu =>
    let ⟨hu0, huE, hrough⟩ := hU u hu
    ⟨goldbach_quartic_cofactor_omega_le_three hu0 huE hEy hrough,
     goldbach_quartic_middle_divisors_card_le_three hP hmin hu0 huE hEy⟩
  have hdef := goldbach_depth1_deficit_and_depth3_finset_sum U
    (fun u => (P_mid.filter (fun p => p ∣ u)).card) isSemi (fun u hu => (hbound u hu).2)
  dsimp only at hdef; exact ⟨hbound, hdef⟩

/-- **Cardano Centered-Cubic Spread & Ferrari Resolvent Positivity on Ordered Quartics (`23-M2` + `24-M4`).** -/
theorem cardano_ferrari_resolvent_strict_pos_of_ordered_quartic
    {m p₁ p₂ p₃ : ℤ} (hm1 : m < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (X Y : ℤ) :
    let y₁ := p₁ * p₂ + p₃ * m; let y₂ := p₁ * p₃ + p₂ * m; let y₃ := p₂ * p₃ + p₁ * m
    let e₁ := p₁ + p₂ + p₃ + m; let e₂ := p₁ * p₂ + p₁ * p₃ + p₁ * m + p₂ * p₃ + p₂ * m + p₃ * m
    let e₃ := p₁ * p₂ * p₃ + p₁ * p₂ * m + p₁ * p₃ * m + p₂ * p₃ * m; let e₄ := p₁ * p₂ * p₃ * m
    let S := p₁ + p₂ + p₃; let Δ₂ := S ^ 2 - 3 * (p₁ * p₂ + p₂ * p₃ + p₃ * p₁)
    let Δ₃ := (3 * p₁ - S) * (3 * p₂ - S) * (3 * p₃ - S)
    let SY := y₁ + y₂ + y₃; let Δ₂Y := SY ^ 2 - 3 * (y₁ * y₂ + y₂ * y₃ + y₃ * y₁)
    let Δ₃Y := (3 * y₁ - SY) * (3 * y₂ - SY) * (3 * y₃ - SY)
    ((X - p₁) * (X - p₂) * (X - p₃) * (X - m) = X ^ 4 - e₁ * X ^ 3 + e₂ * X ^ 2 - e₃ * X + e₄) ∧
    (Y ^ 3 - e₂ * Y ^ 2 + (e₁ * e₃ - 4 * e₄) * Y - (e₁ ^ 2 * e₄ + e₃ ^ 2 - 4 * e₂ * e₄) =
      (Y - y₁) * (Y - y₂) * (Y - y₃)) ∧ y₁ < y₂ ∧ y₂ < y₃ ∧
    (27 * (p₁ * p₂ * p₃) = S ^ 3 - 3 * S * Δ₂ + Δ₃ ∧ 27 * Δ₃ ^ 2 < 4 * (3 * Δ₂) ^ 3) ∧
    (27 * (y₁ * y₂ * y₃) = SY ^ 3 - 3 * SY * Δ₂Y + Δ₃Y ∧ 27 * Δ₃Y ^ 2 < 4 * (3 * Δ₂Y) ^ 3) := by
  dsimp only
  set y₁ := p₁ * p₂ + p₃ * m; set y₂ := p₁ * p₃ + p₂ * m; set y₃ := p₂ * p₃ + p₁ * m
  have hfer := quadruple_ferrari_resolvent_eq_three_middle_pairs p₁ p₂ p₃ m X Y; dsimp only at hfer
  have hpos1 : 0 < (p₁ - m) * (p₃ - p₂) := mul_pos (sub_pos.mpr hm1) (sub_pos.mpr h23)
  have hpos2 : 0 < (p₃ - m) * (p₂ - p₁) := mul_pos (sub_pos.mpr (lt_trans hm1 (lt_trans h12 h23))) (sub_pos.mpr h12)
  have hy12 : y₁ < y₂ := by linarith [show y₂ - y₁ = (p₁ - m) * (p₃ - p₂) by ring]
  have hy23 : y₂ < y₃ := by linarith [show y₃ - y₂ = (p₃ - m) * (p₂ - p₁) by ring]
  have hcp := triprime_cardano_discriminant_strict_pos h12 h23
  have hcy := triprime_cardano_discriminant_strict_pos hy12 hy23
  dsimp only at hcp hcy
  exact ⟨hfer.1, hfer.2.1, hy12, hy23, ⟨hcp.2.1, hcp.2.2.2.2⟩, ⟨hcy.2.1, hcy.2.2.2.2⟩⟩

/-- **Centered Odd-Band `kFlexp` Semiprime Duality & `R_3` Second-Composite Ceilings (`24-M4` + `M7`).** -/
theorem cardano_v4_centered_band_and_second_composite_bridge
    {d v₁ v₂ : ℕ} (hd : 3 ≤ d) (hv₁ : d ≤ v₁) (hv₂ : v₁ ≤ v₂) (hodd1 : v₁ % 2 = 1) (hodd2 : v₂ % 2 = 1) :
    let c := (v₁ + v₂) / 2; let r := (v₂ - v₁) / 2
    v₁ * v₂ = c ^ 2 - r ^ 2 ∧ c ^ 2 - r ^ 2 = (kFlexp c 1 + c) - (kFlexp r 1 + r) ∧
    v₁ * v₂ = 2 * endpointSumFromTo r c - (r + c) ∧ ((v₁ * v₂ : ℕ) : ℤ) = sHat (r : ℤ) (c : ℤ) - ((r : ℤ) + c) ∧
    2 * (v₁ + v₂) ≤ v₁ * v₂ + 3 ∧ 3 * (v₁ + v₂) ≤ v₁ * v₂ + 9 ∧ d * (v₁ + v₂) ≤ v₁ * v₂ + d ^ 2 ∧
    (v₁ < v₂ → ((c : ℤ) ^ 3 - (r : ℤ) ^ 3) / ((c : ℤ) - (r : ℤ)) = (c : ℤ) ^ 2 + (c : ℤ) * r + (r : ℤ) ^ 2) := by
  dsimp only
  set c := (v₁ + v₂) / 2; set r := (v₂ - v₁) / 2
  have hv1_pos : 1 ≤ v₁ := by linarith
  have hband := semiprime_unique_centered_odd_band_bijection hv1_pos hv₂ hodd1 hodd2; dsimp only at hband
  have hodd_c := odd_factor_coordinates hodd1 hodd2 hv₂; dsimp only at hodd_c
  have hr3 := r3_second_composite_universal_ceilings hd hv₁ hv₂; dsimp only at hr3
  rw [add_comm v₂ v₁] at hband
  refine ⟨hband.2.2.2.1, hband.2.2.2.2.2.2.2.1, hodd_c.2.2.2.2.1, hodd_c.2.2.2.2.2,
    hr3.1, hr3.2.1, hr3.2.2, fun _ => ?_⟩
  have hrc : (c : ℤ) ≠ (r : ℤ) := by
    intro heq; have hcr : c = r := Int.ofNat.inj heq
    have hsub : c - r = v₁ := hband.2.1
    rw [hcr, Nat.sub_self] at hsub; linarith
  exact ((folded_square_and_cubic_secant_address_identity (c : ℤ) (r : ℤ)).2.2 hrc).2.1

-- SECTION 2: 4-QUADRANT `!0` ZERO-CARRY SEAM & 8-OCTANT `V_4` (`24-M5` + `24-M4`)

/-- **4-Quadrant `!0` Zero-Carry Seam & `5iBER` Dihedral Step Invariance (`24-M5` + `24-M4`).** -/
theorem fourQuad_bangZero_seam_and_dihedral_step_invariance
    {A : ℕ} (hA : 1 ≤ A) (E E₁ E₂ : ℤ) (c : FourQuadrantSignedGrid A) :
    signedOMCComplement E (fourQuadRecon c) = E + fourQuadRecon (fourQuadFlip c) ∧
    signedOMCComplement E (signedOMCComplement E (fourQuadRecon c)) = fourQuadRecon c ∧
    signedOMCComplement E₂ (signedOMCComplement E₁ (fourQuadRecon c)) = fourQuadRecon c + (E₂ - E₁) ∧
    (∀ hr : 0 < c.r_slot,
      signedOMCComplement E (fourQuadRecon (fourQuadSeamDown c hA hr)) = signedOMCComplement E (fourQuadRecon c) ∧
      toSignedGridCoordOfFourQuad (fourQuadSeamDown c hA hr) = toSignedGridCoordOfFourQuad c) ∧
    (∀ hr : c.r_slot < 0,
      signedOMCComplement E (fourQuadRecon (fourQuadSeamUp c hA hr)) = signedOMCComplement E (fourQuadRecon c) ∧
      toSignedGridCoordOfFourQuad (fourQuadSeamUp c hA hr) = toSignedGridCoordOfFourQuad c) := by
  have hflip := fourQuad_diagonal_bangZero_flip_involutive c
  have hdih := omc5iBER_dihedral_composition_eq_even_step E E₁ E₂ (fourQuadRecon c) 0
  have hseam := fourQuad_toroidal_seam_duality hA; dsimp only at hseam
  refine ⟨by rw [hdih.2.2.1, hflip.2.2.2.2.1], hdih.2.1, hdih.1, fun hr => ?_, fun hr => ?_⟩
  · have hdn := (hseam.1 c hr).1
    exact ⟨by rw [hdn], by rw [(hseam.2.2.2.1 (fourQuadSeamDown c hA hr)).2, (hseam.2.2.2.1 c).2, hdn]⟩
  · have hup := (hseam.2.1 c hr).1
    exact ⟨by rw [hup], by rw [(hseam.2.2.2.1 (fourQuadSeamUp c hA hr)).2, (hseam.2.2.2.1 c).2, hup]⟩

/-- **4-Quadrant `E ↦ E + 2` Dihedral Transport & `#013` Carry 2-Cocycle (`24-M5` + `24-M4`).** -/
theorem fourQuad_stepTwo_dihedral_transport_and_carry_cocycle
    {A : ℕ} (hA : 1 ≤ A) (E x : ℤ) (r₁ r₂ r₃ : ℕ) (c₁ c₂ : FourQuadrantSignedGrid A) :
    signedOMCComplement (E + 2) (signedOMCComplement E x) = x + 2 ∧
    signedOMCComplement (E + 2) x = signedOMCComplement E x + 2 ∧
    (r₁ + r₂) / A = r₁ / A + r₂ / A + carryW A r₁ r₂ ∧
    carryW A r₁ r₂ + carryW A ((r₁ + r₂) % A) r₃ = carryW A r₂ r₃ + carryW A r₁ ((r₂ + r₃) % A) ∧
    (signedOMCComplement (E + 2) (fourQuadRecon c₁) = signedOMCComplement (E + 2) (fourQuadRecon c₂) ↔
      c₁ = c₂ ∨ (∃ hr : 0 < c₁.r_slot, c₂ = fourQuadSeamDown c₁ hA hr) ∨
        (∃ hr : c₁.r_slot < 0, c₂ = fourQuadSeamUp c₁ hA hr)) := by
  have hd := omc5iBER_dihedral_composition_eq_even_step (E + 2) E (E + 2) x 0
  have hc := grid013_carry_two_cocycle_identity hA r₁ r₂ r₃
  have heq := fourQuad_recon_eq_iff_seam_equiv hA c₁ c₂
  refine ⟨by rw [hd.1]; ring, by unfold signedOMCComplement; ring, hc.1, hc.2.1, ?_⟩
  rw [← heq]; exact ⟨fun h => by unfold signedOMCComplement at h; linarith, fun h => by rw [h]⟩

/-- **8-Octant `V_4` Odd-Parity Mirror `(-X, Y, Z)` & `GaussInt` `D_4` Bridge (`24-M5` + `24-M4`).** -/
theorem eightOctant_v4_odd_parity_mirror_and_gauss_d4_bridge
    {X Y Z : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) (k : ℕ) (z : GaussInt) :
    evenParityOctants.length = 4 ∧ oddParityOctants.length = 4 ∧ allEightOctants.length = 8 ∧
    (∀ a ∈ evenParityOctants, ∀ b ∈ evenParityOctants, octantMul a b ∈ evenParityOctants) ∧
    (X = Y * Z → octantParity (octantSignTriple X Y Z) = 1 ∧
      octantSignTriple X Y Z ∈ evenParityOctants ∧ octantXFlip (octantSignTriple X Y Z) ∈ oddParityOctants) ∧
    (X = Y * Z → (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨(octantXFlip (X, Y, Z)).1, 0⟩ ∧
      (pairedImagLift Y Z).1 * (pairedImagLift Y Z).2 = ⟨bangZeroOMCComplement X, 0⟩) ∧
    (unitCircleRotor (k + 4) = unitCircleRotor k ∧
      gaussConj (unitCircleRotor 1 * z) = unitCircleRotor 3 * gaussConj z ∧
      gaussNormSq (unitCircleRotor k * z) = gaussNormSq z) ∧
    (divisorSwap (Y.natAbs, Z.natAbs) = (Y.natAbs, Z.natAbs) ↔ Y.natAbs = Z.natAbs) := by
  have hp := octant_eight_v4_coset_partition
  have ho := eightOctant_real_vs_paired_imaginary_lift hX hY hZ
  have hd := gauss_dihedral_d4_order_eight_relations k z
  have hs := lemniscate_divisor_swap_fixed_iff_square (Y.natAbs, Z.natAbs)
  exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2.1,
    fun hmul => let h1 := ho.2.2.1 hmul; ⟨h1.1, h1.2, (hp.2.2.2.2.2.2.2.1 _ h1.2).2⟩,
    ho.2.2.2.2.2.2.2.2.2, ⟨hd.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1⟩, hs.2.1⟩

/-- **8-Octant `V_4` Invariance of Ferrari Resolvent & Chiral 3-Factor Cubic Closure (`24-M5` + `24-M4`).** -/
theorem eightOctant_v4_ferrari_and_cubic_chiral_closure (p₁ p₂ p₃ m X Y a b c : ℤ) (q₁ q₂ : IntQuat) :
    (((-p₁) * (-p₂) + (-p₃) * (-m) = p₁ * p₂ + p₃ * m) ∧
      ((-p₁) * (-p₃) + (-p₂) * (-m) = p₁ * p₃ + p₂ * m) ∧
      ((-p₂) * (-p₃) + (-p₁) * (-m) = p₂ * p₃ + p₁ * m)) ∧
    (Y ^ 3 - (p₁ * p₂ + p₁ * p₃ + p₁ * m + p₂ * p₃ + p₂ * m + p₃ * m) * Y ^ 2 +
      ((p₁ + p₂ + p₃ + m) * (p₁ * p₂ * p₃ + p₁ * p₂ * m + p₁ * p₃ * m + p₂ * p₃ * m) - 4 * (p₁ * p₂ * p₃ * m)) * Y -
      ((p₁ + p₂ + p₃ + m) ^ 2 * (p₁ * p₂ * p₃ * m) + (p₁ * p₂ * p₃ + p₁ * p₂ * m + p₁ * p₃ * m + p₂ * p₃ * m) ^ 2 -
        4 * (p₁ * p₂ + p₁ * p₃ + p₁ * m + p₂ * p₃ + p₂ * m + p₃ * m) * (p₁ * p₂ * p₃ * m)) =
      (Y - (p₁ * p₂ + p₃ * m)) * (Y - (p₁ * p₃ + p₂ * m)) * (Y - (p₂ * p₃ + p₁ * m))) ∧
    ((X - p₁) * (X - p₂) * (X - p₃) * (X - m) =
      X ^ 4 - (p₁ + p₂ + p₃ + m) * X ^ 3 + (p₁ * p₂ + p₁ * p₃ + p₁ * m + p₂ * p₃ + p₂ * m + p₃ * m) * X ^ 2 -
      (p₁ * p₂ * p₃ + p₁ * p₂ * m + p₁ * p₃ * m + p₂ * p₃ * m) * X + p₁ * p₂ * p₃ * m) ∧
    (eisenAdd (eisenAdd (eisenMul eisenUnit eisenUnit) eisenUnit) (1, 0) = (0, 0) ∧
      eisenMul (eisenMul eisenUnit eisenUnit) eisenUnit = (1, 0) ∧
      eisenMul (eisenMul (0, a) (0, b)) (0, c) = (a * b * c, 0)) ∧
    (qI * qJ * qK = -1 ∧ qK * qJ * qI = 1 ∧ quatNormSq (q₁ * q₂) = quatNormSq q₁ * quatNormSq q₂ ∧
      (⟨0, a, 0, 0⟩ : IntQuat) * ⟨0, 0, b, 0⟩ * ⟨0, 0, 0, c⟩ = ⟨-(a * b * c), 0, 0, 0⟩ ∧
      (⟨0, 0, 0, c⟩ : IntQuat) * ⟨0, 0, b, 0⟩ * ⟨0, a, 0, 0⟩ = ⟨a * b * c, 0, 0, 0⟩) := by
  have hfer := quadruple_ferrari_resolvent_eq_three_middle_pairs p₁ p₂ p₃ m X Y; dsimp only at hfer
  rcases threeFactor_cubic_closure_split_discrete with
    ⟨_, ⟨he1, he2, he3⟩, ⟨_, _, _, _, _, _, hijk, hkji, hqabc⟩⟩
  exact ⟨⟨by ring, by ring, by ring⟩, hfer.2.1, hfer.1, ⟨he1, he2, he3 a b c⟩,
    ⟨hijk, hkji, (intQuat_mul_assoc_and_normSq q₁ q₂ q₁).2, hqabc a b c⟩⟩

-- SECTION 3: `5iBER` DIHEDRAL `E ↦ E + 2` ZERO-PERSISTENCE, TURNOVER & `Γ_N` CONSERVATION

/-- **`5iBER` Dihedral `E ↦ E + 2` Zero-Persistence (`gcd(E - a, E + 2 - a) = 1`) & Odd-Prime Exclusion.** -/
theorem dihedral_stepTwo_zero_persistence_gcd_and_prime_exclusion
    {E a : ℕ} (ha : a ≤ E) (hodd : (E - a) % 2 = 1) :
    Nat.gcd (E - a) (E + 2 - a) = 1 ∧ Nat.Coprime (E - a) (E + 2 - a) ∧
    Disjoint (E - a).primeFactors (E + 2 - a).primeFactors ∧
    (∀ q : ℕ, Nat.Prime q → ¬ (q ∣ E - a ∧ q ∣ E + 2 - a)) ∧
    (∀ p : ℕ, Nat.Prime p → 2 < p → ¬ (p ∣ (E - a) ∧ p ∣ (E - a) + 2)) ∧
    signedOMCComplement ((E + 2 : ℕ) : ℤ) (a : ℤ) = signedOMCComplement (E : ℤ) (a : ℤ) + 2 ∧
    signedOMCComplement ((E + 2 : ℕ) : ℤ) (signedOMCComplement (E : ℤ) (a : ℤ)) = (a : ℤ) + 2 := by
  have hs := step2_upper_coprime_zero_persistence ha hodd
  have hd := omc5iBER_dihedral_composition_eq_even_step (E : ℤ) (E : ℤ) ((E + 2 : ℕ) : ℤ) (a : ℤ) 0
  refine ⟨hs.1.gcd_eq_one, hs.1, hs.2.1, hs.2.2, fun _ hp hp2 => odd_prime_zero_persistence_step_two hp hp2,
    by unfold signedOMCComplement; push_cast; ring, by rw [hd.1]; push_cast; ring⟩

/-- **Dihedral `E ↦ E + 2` Turnover `ΔW = (Rel - Blk) + (Ent_W - Ext_W)`, `Φ_E^{Sh}` & Zero-Slack LPF/GPF.** -/
theorem dihedral_stepTwo_turnover_delta_and_phiSh_conservation
    (E : ℕ) (W_win W_win' : Finset ℕ)
    (hwin : ∀ a ∈ W_win, 2 ≤ a ∧ a + 2 ≤ E) (hwin' : ∀ a ∈ W_win', 2 ≤ a ∧ a + 2 ≤ E + 2) :
    let W_sh := W_win ∩ W_win'
    let Rel := (W_sh.filter (fun a => Nat.Prime a ∧ ¬ Nat.Prime (E - a) ∧ Nat.Prime (E + 2 - a))).card
    let Blk := (W_sh.filter (fun a => Nat.Prime a ∧ Nat.Prime (E - a) ∧ ¬ Nat.Prime (E + 2 - a))).card
    let Ent_W := ((omcWitnessPA (E + 2) W_win') \ W_sh).card
    let Ext_W := ((omcWitnessPA E W_win) \ W_sh).card
    ((omcWitnessPA (E + 2) W_win').card : ℤ) - (omcWitnessPA E W_win).card = ((Rel : ℤ) - Blk) + ((Ent_W : ℤ) - Ext_W) ∧
    phiShEval (E + 2) W_win' 0 0 false - phiShEval E W_win 0 0 false = ((Rel : ℤ) - Blk) + ((Ent_W : ℤ) - Ext_W) ∧
    phiShEval E W_win 0 1 false - phiShEval E W_win 0 0 false = (omcMissSet E W_win).card ∧
    phiShEval (E + 2) W_win' 0 1 false - phiShEval (E + 2) W_win' 0 0 false = (omcMissSet (E + 2) W_win').card ∧
    (∑ q ∈ (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime, (lpfOwnerSlice E W_win q).card) =
      (∑ m ∈ Finset.Icc 2 (E / 2), (omcQSUpperSlice E W_win m).card) ∧
    (∑ q ∈ (Finset.Icc 2 (Nat.sqrt (E + 2))).filter Nat.Prime, (lpfOwnerSlice (E + 2) W_win' q).card) =
      (∑ m ∈ Finset.Icc 2 ((E + 2) / 2), (omcQSUpperSlice (E + 2) W_win' m).card) ∧
    ((omcWitnessPA (E + 2) W_win').card : ℤ) - ((omcWitnessPA E W_win).card : ℤ) =
      (((omcLowerPrimes W_win ∩ omcLowerPrimes W_win').filter
        (fun p => p ∉ omcWitnessPA E W_win ∧ p ∈ omcWitnessPA (E + 2) W_win')).card : ℤ) -
      (((omcLowerPrimes W_win ∩ omcLowerPrimes W_win').filter
        (fun p => p ∈ omcWitnessPA E W_win ∧ p ∉ omcWitnessPA (E + 2) W_win')).card : ℤ) +
      (((omcWitnessPA (E + 2) W_win' \ omcLowerPrimes W_win).card : ℤ) -
        ((omcWitnessPA E W_win \ omcLowerPrimes W_win').card : ℤ)) := by
  dsimp only
  have hbal := step2_window_delta_balance E W_win W_win'; dsimp only at hbal
  have hphi := phiShEval_six_cardinalities_and_quadrants hwin
  have hphi' := phiShEval_six_cardinalities_and_quadrants hwin'
  have hpart := omc_six_card_and_zero_slack_lpf_gpf_partition (fun a ha => (hwin a ha).2)
  have hpart' := omc_six_card_and_zero_slack_lpf_gpf_partition (fun a ha => (hwin' a ha).2)
  have hsub1 : omcWitnessPA E W_win ⊆ omcLowerPrimes W_win := fun a ha =>
    let ⟨hw, hp, _⟩ := Finset.mem_filter.mp ha; Finset.mem_filter.mpr ⟨hw, hp⟩
  have hsub2 : omcWitnessPA (E + 2) W_win' ⊆ omcLowerPrimes W_win' := fun a ha =>
    let ⟨hw, hp, _⟩ := Finset.mem_filter.mp ha; Finset.mem_filter.mpr ⟨hw, hp⟩
  exact ⟨hbal, by rw [hphi.1, hphi'.1, hbal], hphi.2.2.2.2.2.1, hphi'.2.2.2.2.2.1, hpart.2.2.2.2.1, hpart'.2.2.2.2.1,
    goldbach_stepTwo_zeroPersistence_conservation (omcLowerPrimes W_win) (omcLowerPrimes W_win')
      (omcWitnessPA E W_win) (omcWitnessPA (E + 2) W_win') hsub1 hsub2⟩

/-- **Dihedral `E ↦ E + 2` LPF Owner Release & Miss-to-Witness Turnover Conservation.** -/
theorem dihedral_stepTwo_lpf_owner_release_and_miss_turnover
    {E : ℕ} {W_win W_win' : Finset ℕ}
    (hwin : ∀ a ∈ W_win, 2 ≤ a ∧ a + 2 ≤ E) (hwin' : ∀ a ∈ W_win', 2 ≤ a ∧ a + 2 ≤ E + 2) :
    (∀ q a : ℕ, a ∈ lpfOwnerSlice E W_win q → (E - a) % 2 = 1 →
      ¬ (q ∣ E + 2 - a) ∧ a ∉ lpfOwnerSlice (E + 2) W_win' q) ∧
    (∀ a : ℕ, a ∈ omcMissSet E W_win → a ∈ omcMissSet (E + 2) W_win' → (E - a) % 2 = 1 →
      (E - a).minFac ≠ (E + 2 - a).minFac) ∧
    ((omcLowerPrimes W_win').card : ℤ) - (omcLowerPrimes W_win).card =
      (((omcWitnessPA (E + 2) W_win').card : ℤ) - (omcWitnessPA E W_win).card) +
      (((omcMissSet (E + 2) W_win').card : ℤ) - (omcMissSet E W_win).card) ∧
    (omcMissSet (E + 2) W_win').card ≤ (omcLowerPrimes W_win').card := by
  have hpart := omc_six_card_and_zero_slack_lpf_gpf_partition (fun a ha => (hwin a ha).2)
  have hpart' := omc_six_card_and_zero_slack_lpf_gpf_partition (fun a ha => (hwin' a ha).2)
  have hg := r8_1_guard_gb2_disjoint_vs_raw_strike (fun a ha => (hwin' a ha).2); dsimp only at hg
  have hrel : ∀ q a : ℕ, a ∈ lpfOwnerSlice E W_win q → (E - a) % 2 = 1 →
      ¬ (q ∣ E + 2 - a) ∧ a ∉ lpfOwnerSlice (E + 2) W_win' q := by
    intro q a ha_lpf hodd
    obtain ⟨ha_miss, hmin_eq⟩ := Finset.mem_filter.mp ha_lpf
    have haE2 := (hwin a (Finset.mem_filter.mp ha_miss).1).2
    have haE : a ≤ E := by linarith
    have hu2 : 2 ≤ E - a := Nat.le_sub_of_add_le (by linarith)
    have hu_ne1 : E - a ≠ 1 := by linarith
    have hnd : ¬ (q ∣ E + 2 - a) := fun hq2 =>
      (step2_upper_coprime_zero_persistence haE hodd).2.2 q (hmin_eq ▸ Nat.minFac_prime hu_ne1)
        ⟨hmin_eq ▸ Nat.minFac_dvd (E - a), hq2⟩
    exact ⟨hnd, fun ha_lpf' => hnd ((Finset.mem_filter.mp ha_lpf').2 ▸ Nat.minFac_dvd (E + 2 - a))⟩
  refine ⟨hrel, fun a ha_m ha_m' hodd heq => ?_, ?_, hg.1⟩
  · exact (hrel (E - a).minFac a (Finset.mem_filter.mpr ⟨ha_m, rfl⟩) hodd).2
      (Finset.mem_filter.mpr ⟨ha_m', heq.symm⟩)
  · have h1Z := congrArg (fun n : ℕ => (n : ℤ)) hpart.1
    have h2Z := congrArg (fun n : ℕ => (n : ℤ)) hpart'.1
    push_cast at h1Z h2Z; linarith

/-- **`25-M2a` `Γ_N = N! / N#` Residue Conservation, 4-Quadrant Toroidal Lift & Bilateral `E ↦ E + 2` Bridge.** -/
theorem pn1_gamma_residue_conservation_toroidal_and_stepTwo_bridge
    {N q E : ℕ} (hN : 2 ≤ N) (hq_next : IsNextPrimeAboveCutoff N q) (hq3 : 3 ≤ q)
    (M₀ r : ℤ) (C : Finset ℕ) (hC : C ⊆ Finset.range (primorialLighthouse N)) :
    let A := factorialLighthouse N; let W := primorialLighthouse N; let Γ := factorialAnchorGamma N
    (∑ X ∈ Finset.range q, ((factorialWaveBivariatePoly N q).coeff X).eval 1) =
      ((q : ℤ) - 1) * (Γ : ℤ) * (Nat.totient W : ℤ) ∧
    (∑ X ∈ Finset.range q, ((Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u))).card) =
      Γ * Nat.totient (q * W) ∧
    (∀ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W),
      ((Finset.range q).filter (fun X => q ∣ X * A + u)).card = 1) ∧
    (∀ (X : ℤ) (u : ℕ) (_hu : u < A),
      ∃ c : FourQuadrantSignedGrid A, fourQuadRecon c = (A : ℤ) * X + (u : ℤ) ∧
        fourQuadRecon (fourQuadFlip c) = bangZeroOMCComplement ((A : ℤ) * X + (u : ℤ))) ∧
    (W : ℤ) * (transportedLowerRootZ W q M₀ r + transportedUpperRootZ W q M₀ r) ≡ -2 * M₀ [ZMOD (q : ℤ)] ∧
    (pn1BilateralClockCoset C W E q).card = C.card * (q - if q ∣ E then 1 else 2) ∧
    (pn1BilateralClockCoset C W (E + 2) q).card = C.card * (q - if q ∣ (E + 2) then 1 else 2) ∧
    ¬ (q ∣ E ∧ q ∣ (E + 2)) := by
  dsimp only
  set A := factorialLighthouse N; set W := primorialLighthouse N; set Γ := factorialAnchorGamma N
  have hres := pn1_gamma_residue_class_wave_slice_conservation hN hq_next; dsimp only at hres
  have hA1 : 1 ≤ A := (factorialExec_pos_and_dvd N).1
  have hW1 : 1 ≤ W := primorialUpTo_pos N
  have hnot_qW : ¬ (q ∣ W) := fun hd =>
    not_dvd_factorial_of_lt' hq_next.1 hq_next.2.1 (dvd_trans hd (primorialLighthouse_dvd_factorialLighthouse N))
  have hcop : Nat.Coprime W q := (hq_next.1.coprime_iff_not_dvd.mpr hnot_qW).symm
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq3
  have hv9_E := pn1_v9_opposing_flicker_roots_mod_sum_and_bilateral_coset (E := E) hq1 hcop M₀ r C hW1 hq3 hC
  have hv9_E2 := pn1_v9_opposing_flicker_roots_mod_sum_and_bilateral_coset (E := E + 2) hq1 hcop M₀ r C hW1 hq3 hC
  refine ⟨hres.2.1, hres.2.2.1, fun u hu => (hres.1 u hu).2, fun X u hu => ?_,
    hv9_E.2.2.2.1, hv9_E.2.2.2.2.2.2, hv9_E2.2.2.2.2.2.2, odd_prime_zero_persistence_step_two hq_next.1 (by linarith)⟩
  let c : FourQuadrantSignedGrid A :=
    ⟨X, (u : ℤ), Or.inr ⟨hA1, Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.natCast_pos.mpr hA1)) (Int.natCast_nonneg u),
      Int.ofNat_lt.mpr hu⟩⟩
  exact ⟨c, rfl, (fourQuad_diagonal_bangZero_flip_involutive c).2.2.2.2.1⟩

-- SECTION 4: COMPACT `V3-GB-02` MASTER BUNDLE (`def`, NOT `abbrev`)

/-- Compact `V3-GB-02` unification bundle (`def`, not `abbrev`, for `25-M4b` & Capstone `.olean` budget). -/
def V3GB02CardanoToroidalDihedralQuarticBundle : Prop :=
  (∀ {U P_mid : Finset ℕ} {E y : ℕ} (isSemi : ℕ → Bool),
    (∀ p ∈ P_mid, Nat.Prime p) → (∀ p ∈ P_mid, y ≤ p) →
    (∀ u ∈ U, 0 < u ∧ u < E ∧ ∀ p : ℕ, Nat.Prime p → p ∣ u → y ≤ p) → E ≤ y ^ 4 →
    let k : ℕ → ℕ := fun u => (P_mid.filter (fun p => p ∣ u)).card
    let W : ℤ := ((U.filter (fun u => k u = 0)).card : ℤ); let L₁ : ℤ := (U.card : ℤ) - ∑ u ∈ U, (k u : ℤ)
    let S : ℤ := ((U.filter (fun u => k u = 2 ∧ isSemi u = true)).card : ℤ)
    let R : ℤ := ((U.filter (fun u => k u = 2 ∧ isSemi u = false)).card : ℤ)
    let T : ℤ := ((U.filter (fun u => k u = 3)).card : ℤ)
    (∀ u ∈ U, u.primeFactorsList.length ≤ 3 ∧ k u ≤ 3) ∧ L₁ ≤ W ∧ W - L₁ = S + R + 2 * T) ∧
  (∀ {m p₁ p₂ p₃ : ℤ}, m < p₁ → p₁ < p₂ → p₂ < p₃ →
    let y₁ := p₁ * p₂ + p₃ * m; let y₂ := p₁ * p₃ + p₂ * m; let y₃ := p₂ * p₃ + p₁ * m
    let SY := y₁ + y₂ + y₃; let Δ₂Y := SY ^ 2 - 3 * (y₁ * y₂ + y₂ * y₃ + y₃ * y₁)
    let Δ₃Y := (3 * y₁ - SY) * (3 * y₂ - SY) * (3 * y₃ - SY)
    y₁ < y₂ ∧ y₂ < y₃ ∧ 27 * (y₁ * y₂ * y₃) = SY ^ 3 - 3 * SY * Δ₂Y + Δ₃Y ∧ 27 * Δ₃Y ^ 2 < 4 * (3 * Δ₂Y) ^ 3) ∧
  (∀ {A : ℕ} (hA : 1 ≤ A) (E E₁ E₂ : ℤ) (c : FourQuadrantSignedGrid A),
    signedOMCComplement E (fourQuadRecon c) = E + fourQuadRecon (fourQuadFlip c) ∧
    signedOMCComplement E₂ (signedOMCComplement E₁ (fourQuadRecon c)) = fourQuadRecon c + (E₂ - E₁) ∧
    (∀ hr : 0 < c.r_slot,
      signedOMCComplement E (fourQuadRecon (fourQuadSeamDown c hA hr)) = signedOMCComplement E (fourQuadRecon c))) ∧
  (∀ {E a : ℕ}, a ≤ E → (E - a) % 2 = 1 →
    Nat.gcd (E - a) (E + 2 - a) = 1 ∧ (∀ q : ℕ, Nat.Prime q → ¬ (q ∣ E - a ∧ q ∣ E + 2 - a))) ∧
  (∀ (E : ℕ) (W_win W_win' : Finset ℕ),
    (∀ a ∈ W_win, 2 ≤ a ∧ a + 2 ≤ E) → (∀ a ∈ W_win', 2 ≤ a ∧ a + 2 ≤ E + 2) →
    let W_sh := W_win ∩ W_win'
    let Rel := (W_sh.filter (fun a => Nat.Prime a ∧ ¬ Nat.Prime (E - a) ∧ Nat.Prime (E + 2 - a))).card
    let Blk := (W_sh.filter (fun a => Nat.Prime a ∧ Nat.Prime (E - a) ∧ ¬ Nat.Prime (E + 2 - a))).card
    let Ent_W := ((omcWitnessPA (E + 2) W_win') \ W_sh).card
    let Ext_W := ((omcWitnessPA E W_win) \ W_sh).card
    phiShEval (E + 2) W_win' 0 0 false - phiShEval E W_win 0 0 false = ((Rel : ℤ) - Blk) + ((Ent_W : ℤ) - Ext_W))

/-- Unconditional proof of `V3GB02CardanoToroidalDihedralQuarticBundle`. -/
theorem v3_gb_02_cardano_toroidal_dihedral_quartic_turnover_bundle_holds :
    V3GB02CardanoToroidalDihedralQuarticBundle :=
  ⟨fun isSemi hP hmin hU hEy =>
      let h := quartic_cofactor_middle_depth_deficit_and_recovery isSemi hP hmin hU hEy; ⟨h.1, h.2.1, h.2.2.1⟩,
   fun hm1 h12 h23 =>
      let h := cardano_ferrari_resolvent_strict_pos_of_ordered_quartic hm1 h12 h23 0 0
      ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
   fun hA E E₁ E₂ c =>
      let h := fourQuad_bangZero_seam_and_dihedral_step_invariance hA E E₁ E₂ c
      ⟨h.1, h.2.2.1, fun hr => (h.2.2.2.1 hr).1⟩,
   fun ha hodd =>
      let h := dihedral_stepTwo_zero_persistence_gcd_and_prime_exclusion ha hodd; ⟨h.1, h.2.2.2.1⟩,
   fun E W_win W_win' hwin hwin' =>
      (dihedral_stepTwo_turnover_delta_and_phiSh_conservation E W_win W_win' hwin hwin').2.1⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CardanoToroidalDihedralQuarticTurnoverBridge
