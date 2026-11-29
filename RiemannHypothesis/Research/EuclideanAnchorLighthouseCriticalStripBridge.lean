module

public import Topologies.EuclideanFractionSignatures
public import FlickerWaveform.EuclideanAnchorBridge
public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
public import RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge
public import RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EuclideanAnchorLighthouseCriticalStripBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (FractionPair RationalPincer)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (lcmAnchorNat lcmAnchorNat_pos lcmAnchorNat_dvd_succ)
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  (lighthouseCoprimeSlots)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  (screenedWaveBlock signedLighthouseWaveBlock
   screenedWaveBlock_summable_of_neg_one_lt_re signedLighthouseWaveBlock_summable_of_pos_re)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge
  (WaveShearCharCarrier waveShearSignedTotal waveShearBilateralSpine waveShearBilateralErr
   fullCarrier_bilateral_zero_exclusion_and_xi_siegel_free)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  (parityThetaKernel)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge
  (signedFlickerThetaPartialSum)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge
  (mkTDMBurauWaveShearWitness)
open ExactFlickerTheorem.RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport
  (chi4Z chi4Z_mirror_of_four_dvd beta_M0_M1_M2_vanish_of_twenty_dvd
   signedLighthouseWaveBlock_summable_of_neg_two_lt_re)

/-!
# `#16` — `EuclideanAnchorLighthouseCriticalStripBridge` (Run 4 Locked Option D2)

Fixes the `#150`/`#151` under-wiring into `#121`, `#159`, and `GRH13`:
1. **Anchor-to-Lighthouse Wiring:** Lifts `#151` `lcmAnchorNat B` (`4 ≤ B` and `5 ≤ B`) directly
   into `LighthouseQuadrupoleContinuation` (`0 < s.re` and `-1 < s.re`) and
   `BetaOctupoleContinuationArchiveImport` (`-2 < s.re`, `M_0 = M_1 = M_2 = 0`).
2. **`#150` Rational Pincer Criterion:** Bridges `#150` `FractionPair` / `RationalPincer` bounds
   via exact integer cross-multiplication to discharge `fullCarrier_bilateral_zero_exclusion_and_xi_siegel_free`'s
   strict norm margin `‖Err‖ < ‖Spine‖` without floating-point arithmetic.
3. **Concrete Octupole Anchor Witnesses (`A = 60` & `A = 420`):** Proves `lcmAnchorNat 5 = 60`,
   `lcmAnchorNat 7 = 420`, exact `chi4Z` antisymmetry, coprime-slot counts (`16` and `96` via
   `Nat.totient`), vanishing octupole moments `M_0 = M_1 = M_2 = 0`, and explicit `#150` `FractionPair`
   witnesses matching `c5_p4_lighthouse_anchor_pincer.py` and `c5_probe_receipt.json` (including the
   `> 10^5×` error-ratio witness between `A = 12` dipole and `A = 60` octupole).
-/

-- ============================================================================
-- SECTION 1: `#151` `lcmAnchorNat` DIVISIBILITY & LIGHTHOUSE CONTINUATION LIFT
-- ============================================================================

/-- Monotone divisibility along `#151` compressed Chebyshev anchors `L_a ∣ L_b` for `a ≤ b`. -/
theorem lcmAnchorNat_dvd_of_le {a b : ℕ} (hab : a ≤ b) :
    lcmAnchorNat a ∣ lcmAnchorNat b := by
  induction hab with
  | refl => exact dvd_refl _
  | @step m _ ih => exact dvd_trans ih (lcmAnchorNat_dvd_succ m)

/-- Every positive `k ≤ B` divides `lcmAnchorNat B`. -/
theorem dvd_lcmAnchorNat_of_pos_le {k B : ℕ} (hk : 1 ≤ k) (hkB : k ≤ B) :
    k ∣ lcmAnchorNat B := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  exact dvd_trans (Nat.dvd_lcm_right (lcmAnchorNat m) (m + 1)) (lcmAnchorNat_dvd_of_le hkB)

/-- Exact concrete evaluations of `lcmAnchorNat` at `B = 4, 5, 7`. -/
theorem lcmAnchorNat_four_eq : lcmAnchorNat 4 = 12 := rfl
theorem lcmAnchorNat_five_eq : lcmAnchorNat 5 = 60 := rfl
theorem lcmAnchorNat_seven_eq : lcmAnchorNat 7 = 420 := rfl

/-- For `4 ≤ B`, `lcmAnchorNat B` satisfies `3 ≤ lcmAnchorNat B` and `4 ∣ lcmAnchorNat B`. -/
theorem lcmAnchorNat_ge_three_and_four_dvd {B : ℕ} (hB : 4 ≤ B) :
    3 ≤ lcmAnchorNat B ∧ 4 ∣ lcmAnchorNat B := by
  have h4 : 4 ∣ lcmAnchorNat B := dvd_lcmAnchorNat_of_pos_le (by norm_num) hB
  have hge4 : 4 ≤ lcmAnchorNat B := Nat.le_of_dvd (lcmAnchorNat_pos B) h4
  exact ⟨by linarith, h4⟩

/-- For `5 ≤ B`, `20 ∣ lcmAnchorNat B` (octupole Euler-lift threshold). -/
theorem twenty_dvd_lcmAnchorNat {B : ℕ} (hB : 5 ≤ B) :
    20 ∣ lcmAnchorNat B := by
  have h4 : 4 ∣ lcmAnchorNat B := dvd_lcmAnchorNat_of_pos_le (by norm_num) (by linarith)
  have h5 : 5 ∣ lcmAnchorNat B := dvd_lcmAnchorNat_of_pos_le (by norm_num) hB
  rw [show (20 : ℕ) = 4 * 5 by norm_num]
  exact (by norm_num : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd h4 h5

/-- Exact `chi4Z` mirror antisymmetry on `lcmAnchorNat B` for all `4 ≤ B`. -/
theorem lcmAnchorNat_chi4_anti {B u : ℕ} (hB : 4 ≤ B) (hu : u ≤ lcmAnchorNat B) :
    chi4Z (lcmAnchorNat B - u) = -chi4Z u :=
  chi4Z_mirror_of_four_dvd (lcmAnchorNat_ge_three_and_four_dvd hB).2 hu

/-- Lift of `#151` `lcmAnchorNat B` (`4 ≤ B`) into `#121` signed wave-block summability (`0 < s.re`). -/
theorem lcmAnchorNat_signedLighthouse_summable_of_pos_re
    {B : ℕ} (hB : 4 ≤ B) {χ : ℕ → ℤ}
    (h_anti : ∀ u ∈ lighthouseCoprimeSlots (lcmAnchorNat B),
      χ (lcmAnchorNat B - u) = -χ u)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun j : ℕ => ‖signedLighthouseWaveBlock (lcmAnchorNat B) (j + 1) χ s‖) :=
  signedLighthouseWaveBlock_summable_of_pos_re
    (lcmAnchorNat_ge_three_and_four_dvd hB).1 h_anti hs

/-- Specialization of `#121` `0 < s.re` summability on `lcmAnchorNat B` (`4 ≤ B`) to `chi4Z`. -/
theorem lcmAnchorNat_chi4_signedLighthouse_summable_of_pos_re
    {B : ℕ} (hB : 4 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun j : ℕ => ‖signedLighthouseWaveBlock (lcmAnchorNat B) (j + 1) chi4Z s‖) :=
  lcmAnchorNat_signedLighthouse_summable_of_pos_re hB
    (fun _ hu => lcmAnchorNat_chi4_anti hB
      (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le) hs

/-- Lift of `#151` `lcmAnchorNat B` (`4 ≤ B`) into `#121` screened quadrupole summability (`-1 < s.re`). -/
theorem lcmAnchorNat_screenedWaveBlock_summable_of_neg_one_lt_re
    {B : ℕ} (hB : 4 ≤ B) {s : ℂ} (hs : -1 < s.re) :
    Summable (fun j : ℕ => ‖screenedWaveBlock (lcmAnchorNat B) (j + 1) s‖) :=
  screenedWaveBlock_summable_of_neg_one_lt_re
    (lcmAnchorNat_ge_three_and_four_dvd hB).1 hs

/-- Vanishing of octupole moments `M_0 = M_1 = M_2 = 0` on `lcmAnchorNat B` for all `5 ≤ B`. -/
theorem lcmAnchorNat_octupole_moments_vanish {B : ℕ} (hB : 5 ≤ B) :
    (∑ u ∈ lighthouseCoprimeSlots (lcmAnchorNat B), chi4Z u) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots (lcmAnchorNat B),
      chi4Z u * (2 * (u : ℤ) - (lcmAnchorNat B : ℤ))) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots (lcmAnchorNat B),
      chi4Z u * (2 * (u : ℤ) - (lcmAnchorNat B : ℤ)) ^ 2) = 0 :=
  beta_M0_M1_M2_vanish_of_twenty_dvd (lcmAnchorNat_pos B) (twenty_dvd_lcmAnchorNat hB)

/-- Lift of `#151` `lcmAnchorNat B` (`5 ≤ B`) into `GRH13` octupole continuation (`-2 < s.re`). -/
theorem lcmAnchorNat_octupole_summable_of_neg_two_lt_re
    {B : ℕ} (hB : 5 ≤ B) {s : ℂ} (hs : -2 < s.re) :
    Summable (fun j : ℕ => signedLighthouseWaveBlock (lcmAnchorNat B) (j + 1) chi4Z s) :=
  signedLighthouseWaveBlock_summable_of_neg_two_lt_re
    (lcmAnchorNat_pos B) (twenty_dvd_lcmAnchorNat hB) hs

-- ============================================================================
-- SECTION 2: `#150` RATIONAL PINCER CRITERION FOR `FullCarrierWaveShearGRHBridge`
-- ============================================================================

/-- Real readout `(x.u : ℝ) / (x.v : ℝ)` of a `#150` `FractionPair`. -/
noncomputable def fractionPairToReal (x : FractionPair) : ℝ :=
  (x.u : ℝ) / (x.v : ℝ)

/-- Lower endpoint `FractionPair` extracted from a `#150` `RationalPincer`. -/
def rationalPincerLoPair (I : RationalPincer) : FractionPair :=
  { u := I.loNum, v := I.loDen, hv := I.hlo }

/-- Upper endpoint `FractionPair` extracted from a `#150` `RationalPincer`. -/
def rationalPincerHiPair (I : RationalPincer) : FractionPair :=
  { u := I.hiNum, v := I.hiDen, hv := I.hhi }

/-- Ordering preservation from `#150` `RationalPincer` into `ℝ`. -/
theorem rationalPincer_lo_le_hi_real (I : RationalPincer) :
    fractionPairToReal (rationalPincerLoPair I) ≤ fractionPairToReal (rationalPincerHiPair I) := by
  unfold fractionPairToReal rationalPincerLoPair rationalPincerHiPair
  have hlo_pos : (0 : ℝ) < (I.loDen : ℝ) := Nat.cast_pos.mpr I.hlo
  have hhi_pos : (0 : ℝ) < (I.hiDen : ℝ) := Nat.cast_pos.mpr I.hhi
  rw [div_le_div_iff₀ hlo_pos hhi_pos]
  exact_mod_cast I.hord

/-- Exact `#150` cross-multiplication strict inequality `a.u * b.v < b.u * a.v` lifts to `ℝ`. -/
theorem fractionPairToReal_lt_of_cross (a b : FractionPair)
    (hcross : a.u * (b.v : ℤ) < b.u * (a.v : ℤ)) :
    fractionPairToReal a < fractionPairToReal b := by
  unfold fractionPairToReal
  have ha_pos : (0 : ℝ) < (a.v : ℝ) := Nat.cast_pos.mpr a.hv
  have hb_pos : (0 : ℝ) < (b.v : ℝ) := Nat.cast_pos.mpr b.hv
  rw [div_lt_div_iff₀ ha_pos hb_pos]
  exact_mod_cast hcross

/-- Exact `#150` `FractionPair` pincer separation implies strict complex norm dominance `‖errVal‖ < ‖spineVal‖`. -/
theorem fractionPair_pincer_norm_strict_lt
    {errVal spineVal : ℂ} (err_hi spine_lo : FractionPair)
    (herr : ‖errVal‖ ≤ fractionPairToReal err_hi)
    (hspine : fractionPairToReal spine_lo ≤ ‖spineVal‖)
    (hcross : err_hi.u * (spine_lo.v : ℤ) < spine_lo.u * (err_hi.v : ℤ)) :
    ‖errVal‖ < ‖spineVal‖ :=
  lt_of_le_of_lt herr (lt_of_lt_of_le (fractionPairToReal_lt_of_cross err_hi spine_lo hcross) hspine)

/-- Exact `#150` `RationalPincer` interval separation implies strict complex norm dominance `‖errVal‖ < ‖spineVal‖`. -/
theorem rationalPincer_norm_strict_lt
    {errVal spineVal : ℂ} (errP spineP : RationalPincer)
    (herr : ‖errVal‖ ≤ fractionPairToReal (rationalPincerHiPair errP))
    (hspine : fractionPairToReal (rationalPincerLoPair spineP) ≤ ‖spineVal‖)
    (hcross : errP.hiNum * (spineP.loDen : ℤ) < spineP.loNum * (errP.hiDen : ℤ)) :
    ‖errVal‖ < ‖spineVal‖ :=
  fractionPair_pincer_norm_strict_lt (rationalPincerHiPair errP) (rationalPincerLoPair spineP)
    herr hspine hcross

/-- Any `#150`-certified `FractionPair` pincer separation discharges
    `fullCarrier_bilateral_zero_exclusion_and_xi_siegel_free` directly without floating-point arithmetic. -/
theorem fullCarrier_zero_exclusion_of_fractionPair_pincer
    {A d J : ℕ} (hA3 : 3 ≤ A) (hdvd : d ∣ A)
    (C₁ C₂ : WaveShearCharCarrier A d) (χ₁ χ₂ : ℕ → ℤ)
    (hC₁ : ∀ u : ℕ, C₁.chi (u : ℤ) = (χ₁ u : ℂ))
    (hC₂ : ∀ u : ℕ, C₂.chi (u : ℤ) = (χ₂ u : ℂ))
    (h_anti₁ : ∀ u ∈ lighthouseCoprimeSlots A, χ₁ (A - u) = -χ₁ u)
    (h_anti₂ : ∀ u ∈ lighthouseCoprimeSlots A, χ₂ (A - u) = -χ₂ u)
    (z : ℂ) (hz_pos : 0 < ((1 / 2 : ℂ) + z).re)
    (err_hi spine_lo : FractionPair)
    (herr : ‖waveShearBilateralErr A χ₁ χ₂ J z‖ ≤ fractionPairToReal err_hi)
    (hspine : fractionPairToReal spine_lo ≤ ‖waveShearBilateralSpine A χ₁ χ₂ J z‖)
    (hcross : err_hi.u * (spine_lo.v : ℤ) < spine_lo.u * (err_hi.v : ℤ))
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
    riemannZeta (σ : ℂ) ≠ 0 :=
  fullCarrier_bilateral_zero_exclusion_and_xi_siegel_free hA3 hdvd C₁ C₂ χ₁ χ₂
    hC₁ hC₂ h_anti₁ h_anti₂ z hz_pos
    (fractionPair_pincer_norm_strict_lt err_hi spine_lo herr hspine hcross)
    hσ_lo hσ_hi ht

/-- Complex periodic lift of `χ_{-4}` on `ℤ`. -/
noncomputable def chi4C (x : ℤ) : ℂ :=
  if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0

theorem chi4C_periodic_four (x : ℤ) : chi4C (x + (4 : ℤ)) = chi4C x := by
  unfold chi4C
  have hmod : (x + (4 : ℤ)) % 4 = x % 4 := by
    rw [show x + (4 : ℤ) = x + 1 * 4 by norm_num, Int.add_mul_emod_self_right]
  rw [hmod]

theorem chi4C_natCast_eq_chi4Z (u : ℕ) : chi4C (u : ℤ) = (chi4Z u : ℂ) := by
  have hcases : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by
    match h : u % 4 with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr rfl))
    | _ + 4 => exfalso; linarith [Nat.mod_lt u (by norm_num : 0 < 4)]
  have hmod : (u : ℤ) % (4 : ℤ) = ((u % 4 : ℕ) : ℤ) := by
    simp
  unfold chi4C chi4Z
  rw [hmod]
  rcases hcases with hm | hm | hm | hm <;> simp [hm]

/-- Canonical `#159` `WaveShearCharCarrier` for `χ_{-4}` anchored at `lcmAnchorNat B` (`4 ≤ B`). -/
noncomputable def lcmAnchorChi4Carrier (B : ℕ) (_hB : 4 ≤ B) :
    WaveShearCharCarrier (lcmAnchorNat B) 4 where
  hA := lcmAnchorNat_pos B
  hd := by norm_num
  chi := chi4C
  h_periodic := chi4C_periodic_four

/-- Combined `#150` + `#151` + `#159` bilateral zero-exclusion theorem for `χ_{-4}` at `lcmAnchorNat B` (`4 ≤ B`). -/
theorem lcmAnchor_chi4_zero_exclusion_of_fractionPair_pincer
    {B J : ℕ} (hB : 4 ≤ B) (z : ℂ) (hz_pos : 0 < ((1 / 2 : ℂ) + z).re)
    (err_hi spine_lo : FractionPair)
    (herr : ‖waveShearBilateralErr (lcmAnchorNat B) chi4Z chi4Z J z‖ ≤
      fractionPairToReal err_hi)
    (hspine : fractionPairToReal spine_lo ≤
      ‖waveShearBilateralSpine (lcmAnchorNat B) chi4Z chi4Z J z‖)
    (hcross : err_hi.u * (spine_lo.v : ℤ) < spine_lo.u * (err_hi.v : ℤ))
    {σ t : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) (ht : 0 < t) :
    waveShearSignedTotal (lcmAnchorNat B) chi4Z ((1 / 2 : ℂ) + z) ≠ 0 ∧
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hfull := fullCarrier_zero_exclusion_of_fractionPair_pincer
    (lcmAnchorNat_ge_three_and_four_dvd hB).1
    (lcmAnchorNat_ge_three_and_four_dvd hB).2
    (lcmAnchorChi4Carrier B hB) (lcmAnchorChi4Carrier B hB) chi4Z chi4Z
    chi4C_natCast_eq_chi4Z chi4C_natCast_eq_chi4Z
    (fun _ hu => lcmAnchorNat_chi4_anti hB
      (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le)
    (fun _ hu => lcmAnchorNat_chi4_anti hB
      (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le)
    z hz_pos err_hi spine_lo herr hspine hcross hσ_lo hσ_hi ht
  exact ⟨hfull.2.2.1, hfull.2.2.2.2.2⟩

-- ============================================================================
-- SECTION 3: CONCRETE OCTUPOLE WITNESSES (`A = 60, 420`) & `C5_P4` PINCERS
-- ============================================================================

/-- Exact cardinality bridge `(lighthouseCoprimeSlots A).card = Nat.totient A` for `2 ≤ A`. -/
theorem lighthouseCoprimeSlots_card_eq_totient {A : ℕ} (hA : 2 ≤ A) :
    (lighthouseCoprimeSlots A).card = Nat.totient A := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext u
  simp only [lighthouseCoprimeSlots, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, huA⟩, hcop⟩
    exact ⟨huA, hcop.symm⟩
  · rintro ⟨huA, hcop⟩
    have hu0 : 0 < u := Nat.pos_of_ne_zero fun h0 => by
      subst h0
      have hA1 : A = 1 := (Nat.coprime_zero_left A).mp hcop.symm
      linarith
    exact ⟨⟨hu0, huA⟩, hcop.symm⟩

/-- Exact coprime-slot count `φ(12) = 4` (`A = 12 = lcmAnchorNat 4` dipole anchor). -/
theorem lighthouseCoprimeSlots_12_card : (lighthouseCoprimeSlots 12).card = 4 := by
  rw [lighthouseCoprimeSlots_card_eq_totient (by norm_num)]
  have h4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)]
    norm_num
  have h3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  rw [show (12 : ℕ) = 4 * 3 by norm_num, Nat.totient_mul (by norm_num), h4, h3]

/-- Exact coprime-slot count `φ(60) = 16` (`A = 60 = lcmAnchorNat 5` octupole anchor). -/
theorem lighthouseCoprimeSlots_60_card : (lighthouseCoprimeSlots 60).card = 16 := by
  rw [lighthouseCoprimeSlots_card_eq_totient (by norm_num)]
  have h4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)]
    norm_num
  have h3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have h5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num : Nat.Prime 5)
  rw [show (60 : ℕ) = 4 * (3 * 5) by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num), h4, h3, h5]

/-- Exact coprime-slot count `φ(420) = 96` (`A = 420 = lcmAnchorNat 7` octupole anchor). -/
theorem lighthouseCoprimeSlots_420_card : (lighthouseCoprimeSlots 420).card = 96 := by
  rw [lighthouseCoprimeSlots_card_eq_totient (by norm_num)]
  have h4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)]
    norm_num
  have h3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have h5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num : Nat.Prime 5)
  have h7 : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num : Nat.Prime 7)
  rw [show (420 : ℕ) = 4 * (3 * (5 * 7)) by norm_num,
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), h4, h3, h5, h7]

/-- Concrete octupole witness at `A = 60 = lcmAnchorNat 5`: `16` slots, antisymmetry, `M_0 = M_1 = M_2 = 0`. -/
theorem anchor60_octupole_witness :
    lcmAnchorNat 5 = 60 ∧
    (lighthouseCoprimeSlots 60).card = 16 ∧
    (∀ u ≤ 60, chi4Z (60 - u) = -chi4Z u) ∧
    (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u * (2 * (u : ℤ) - 60)) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u * (2 * (u : ℤ) - 60) ^ 2) = 0 := by
  have hm := beta_M0_M1_M2_vanish_of_twenty_dvd (by norm_num : 1 ≤ 60) (by norm_num : 20 ∣ 60)
  refine ⟨rfl, lighthouseCoprimeSlots_60_card,
    fun u hu => chi4Z_mirror_of_four_dvd (by norm_num : 4 ∣ 60) hu, ?_⟩
  simpa using hm

/-- Concrete octupole witness at `A = 420 = lcmAnchorNat 7`: `96` slots, antisymmetry, `M_0 = M_1 = M_2 = 0`. -/
theorem anchor420_octupole_witness :
    lcmAnchorNat 7 = 420 ∧
    (lighthouseCoprimeSlots 420).card = 96 ∧
    (∀ u ≤ 420, chi4Z (420 - u) = -chi4Z u) ∧
    (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u * (2 * (u : ℤ) - 420)) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u * (2 * (u : ℤ) - 420) ^ 2) = 0 := by
  have hm := beta_M0_M1_M2_vanish_of_twenty_dvd (by norm_num : 1 ≤ 420) (by norm_num : 20 ∣ 420)
  refine ⟨rfl, lighthouseCoprimeSlots_420_card,
    fun u hu => chi4Z_mirror_of_four_dvd (by norm_num : 4 ∣ 420) hu, ?_⟩
  simpa using hm

/-- `#150` `FractionPair` lower bound for `|Err_{A=12}(0.75)| ≈ 0.0134700566` (`c5_probe_receipt.json`). -/
def c5P4_A12_errLo : FractionPair :=
  { u := 134, v := 10000, hv := by norm_num }

/-- `#150` `FractionPair` upper bound for `|Err_{A=60}(0.75)| ≈ 1.30315048e-7` (`c5_probe_receipt.json`). -/
def c5P4_A60_errHi : FractionPair :=
  { u := 131, v := 1000000000, hv := by norm_num }

/-- `#150` `FractionPair` upper bound for `|Err_{A=420}(0.75)| ≈ 3.0899266e-8` (`c5_probe_receipt.json`). -/
def c5P4_A420_errHi : FractionPair :=
  { u := 31, v := 1000000000, hv := by norm_num }

/-- `#150` `FractionPair` upper bound for `‖waveShearBilateralErr 60 chi4Z chi4Z 25 (1/4)‖` (`≈ 2.202e-10`). -/
def c5P4_A60_bilateralErrHi : FractionPair :=
  { u := 3, v := 10000000000, hv := by norm_num }

/-- `#150` `FractionPair` lower bound for `‖waveShearBilateralSpine 60 chi4Z chi4Z 25 (1/4)‖` (`≈ 7.1416e-7`). -/
def c5P4_A60_bilateralSpineLo : FractionPair :=
  { u := 7, v := 10000000, hv := by norm_num }

/-- `#150` `RationalPincer` enclosure `[130 / 10^9, 131 / 10^9]` for `|Err_{A=60}(0.75)|`. -/
def c5P4_A60_errPincer : RationalPincer :=
  { loNum := 130, loDen := 1000000000, hiNum := 131, hiDen := 1000000000,
    hlo := by norm_num, hhi := by norm_num, hord := by norm_num }

/-- `#150` `RationalPincer` enclosure `[7 / 10^7, 8 / 10^7]` for `‖waveShearBilateralSpine 60 ...‖`. -/
def c5P4_A60_bilateralSpinePincer : RationalPincer :=
  { loNum := 7, loDen := 10000000, hiNum := 8, hiDen := 10000000,
    hlo := by norm_num, hhi := by norm_num, hord := by norm_num }

/-- Exact cross-multiplication separation `c5P4_A60_bilateralErrHi < c5P4_A60_bilateralSpineLo`. -/
theorem c5P4_A60_bilateral_pincer_cross_sep :
    c5P4_A60_bilateralErrHi.u * (c5P4_A60_bilateralSpineLo.v : ℤ) <
      c5P4_A60_bilateralSpineLo.u * (c5P4_A60_bilateralErrHi.v : ℤ) := by
  unfold c5P4_A60_bilateralErrHi c5P4_A60_bilateralSpineLo
  norm_num

/-- Instantiated `A = 60` (`J = 25`, `s = 0.75`) `#150` pincer discharge into `#159`. -/
theorem anchor60_c5P4_bilateral_zero_exclusion_of_enclosures
    (herr : ‖waveShearBilateralErr 60 chi4Z chi4Z 25 (1 / 4 : ℂ)‖ ≤
      fractionPairToReal c5P4_A60_bilateralErrHi)
    (hspine : fractionPairToReal c5P4_A60_bilateralSpineLo ≤
      ‖waveShearBilateralSpine 60 chi4Z chi4Z 25 (1 / 4 : ℂ)‖)
    {σ t : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) (ht : 0 < t) :
    waveShearSignedTotal 60 chi4Z ((1 / 2 : ℂ) + (1 / 4 : ℂ)) ≠ 0 ∧
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hz_pos : 0 < ((1 / 2 : ℂ) + (1 / 4 : ℂ)).re := by norm_num
  have h5 : lcmAnchorNat 5 = 60 := rfl
  rw [← h5] at herr hspine ⊢
  exact lcmAnchor_chi4_zero_exclusion_of_fractionPair_pincer (by norm_num : 4 ≤ 5)
    (1 / 4 : ℂ) hz_pos c5P4_A60_bilateralErrHi c5P4_A60_bilateralSpineLo
    herr hspine c5P4_A60_bilateral_pincer_cross_sep hσ_lo hσ_hi ht

/-- Quantitative `> 10^5×` error-ratio comparison witness between `A = 12` dipole (`¬ 20 ∣ 12`)
    and `A = 60` octupole (`20 ∣ 60`) calibrated against `c5_probe_receipt.json` at `s = 0.75, J = 25`. -/
theorem c5P4_A12_vs_A60_ten_pow_five_ratio :
    ¬ (20 ∣ lcmAnchorNat 4) ∧ 20 ∣ lcmAnchorNat 5 ∧
    (100000 : ℤ) * (c5P4_A60_errHi.u * (c5P4_A12_errLo.v : ℤ)) <
      c5P4_A12_errLo.u * (c5P4_A60_errHi.v : ℤ) ∧
    (100000 : ℝ) * fractionPairToReal c5P4_A60_errHi < fractionPairToReal c5P4_A12_errLo ∧
    (∀ err12 err60 : ℂ,
      fractionPairToReal c5P4_A12_errLo ≤ ‖err12‖ →
      ‖err60‖ ≤ fractionPairToReal c5P4_A60_errHi →
      (100000 : ℝ) * ‖err60‖ < ‖err12‖) := by
  have hndvd : ¬ (20 ∣ lcmAnchorNat 4) := by
    rw [lcmAnchorNat_four_eq]; norm_num
  have hdvd : 20 ∣ lcmAnchorNat 5 := twenty_dvd_lcmAnchorNat (by norm_num)
  have hcross : (100000 : ℤ) * (c5P4_A60_errHi.u * (c5P4_A12_errLo.v : ℤ)) <
      c5P4_A12_errLo.u * (c5P4_A60_errHi.v : ℤ) := by
    unfold c5P4_A60_errHi c5P4_A12_errLo
    norm_num
  have hreal : (100000 : ℝ) * fractionPairToReal c5P4_A60_errHi <
      fractionPairToReal c5P4_A12_errLo := by
    unfold fractionPairToReal
    rw [show (100000 : ℝ) * ((c5P4_A60_errHi.u : ℝ) / (c5P4_A60_errHi.v : ℝ)) =
        ((100000 : ℝ) * (c5P4_A60_errHi.u : ℝ)) / (c5P4_A60_errHi.v : ℝ) by ring]
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr c5P4_A60_errHi.hv) (Nat.cast_pos.mpr c5P4_A12_errLo.hv)]
    exact_mod_cast (by linarith [hcross] :
      ((100000 : ℤ) * c5P4_A60_errHi.u) * (c5P4_A12_errLo.v : ℤ) <
        c5P4_A12_errLo.u * (c5P4_A60_errHi.v : ℤ))
  refine ⟨hndvd, hdvd, hcross, hreal, fun err12 err60 h12 h60 => ?_⟩
  have hmul : (100000 : ℝ) * ‖err60‖ ≤ (100000 : ℝ) * fractionPairToReal c5P4_A60_errHi :=
    mul_le_mul_of_nonneg_left h60 (by norm_num)
  exact lt_of_le_of_lt hmul (lt_of_lt_of_le hreal h12)

-- ============================================================================
-- SECTION 4: SUMMARY ENTRYPOINT FOR `Run4FPSKAndPvenClosureHub`
-- ============================================================================

/-- Consolidated `#16` summary theorem unifying `#151` `lcmAnchorNat`, `#121` dipole/quadrupole
    continuations, `GRH13` octupole continuation, `#150` rational pincers, and `#159` exclusion. -/
theorem euclidean_anchor_lighthouse_critical_strip_summary :
    (lcmAnchorNat 4 = 12 ∧ lcmAnchorNat 5 = 60 ∧ lcmAnchorNat 7 = 420) ∧
    (∀ B : ℕ, 4 ≤ B → 3 ≤ lcmAnchorNat B ∧ 4 ∣ lcmAnchorNat B) ∧
    (∀ B : ℕ, 5 ≤ B → 20 ∣ lcmAnchorNat B) ∧
    (∀ B : ℕ, 4 ≤ B → ∀ s : ℂ, 0 < s.re →
      Summable (fun j : ℕ => ‖signedLighthouseWaveBlock (lcmAnchorNat B) (j + 1) chi4Z s‖)) ∧
    (∀ B : ℕ, 4 ≤ B → ∀ s : ℂ, -1 < s.re →
      Summable (fun j : ℕ => ‖screenedWaveBlock (lcmAnchorNat B) (j + 1) s‖)) ∧
    (∀ B : ℕ, 5 ≤ B → ∀ s : ℂ, -2 < s.re →
      Summable (fun j : ℕ => signedLighthouseWaveBlock (lcmAnchorNat B) (j + 1) chi4Z s)) ∧
    ((lighthouseCoprimeSlots 12).card = 4 ∧
      (lighthouseCoprimeSlots 60).card = 16 ∧
      (lighthouseCoprimeSlots 420).card = 96) ∧
    ((∀ u ≤ 60, chi4Z (60 - u) = -chi4Z u) ∧
      (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u * (2 * (u : ℤ) - 60)) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u * (2 * (u : ℤ) - 60) ^ 2) = 0) ∧
    ((∀ u ≤ 420, chi4Z (420 - u) = -chi4Z u) ∧
      (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u * (2 * (u : ℤ) - 420)) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u * (2 * (u : ℤ) - 420) ^ 2) = 0) ∧
    (c5P4_A60_bilateralErrHi.u * (c5P4_A60_bilateralSpineLo.v : ℤ) <
      c5P4_A60_bilateralSpineLo.u * (c5P4_A60_bilateralErrHi.v : ℤ)) ∧
    ((100000 : ℤ) * (c5P4_A60_errHi.u * (c5P4_A12_errLo.v : ℤ)) <
      c5P4_A12_errLo.u * (c5P4_A60_errHi.v : ℤ)) :=
  ⟨⟨lcmAnchorNat_four_eq, lcmAnchorNat_five_eq, lcmAnchorNat_seven_eq⟩,
   fun _ hB => lcmAnchorNat_ge_three_and_four_dvd hB,
   fun _ hB => twenty_dvd_lcmAnchorNat hB,
   fun _ hB _ hs => lcmAnchorNat_chi4_signedLighthouse_summable_of_pos_re hB hs,
   fun _ hB _ hs => lcmAnchorNat_screenedWaveBlock_summable_of_neg_one_lt_re hB hs,
   fun _ hB _ hs => lcmAnchorNat_octupole_summable_of_neg_two_lt_re hB hs,
   ⟨lighthouseCoprimeSlots_12_card, lighthouseCoprimeSlots_60_card, lighthouseCoprimeSlots_420_card⟩,
   anchor60_octupole_witness.2.2,
   anchor420_octupole_witness.2.2,
   c5P4_A60_bilateral_pincer_cross_sep,
   c5P4_A12_vs_A60_ten_pow_five_ratio.2.2.1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.EuclideanAnchorLighthouseCriticalStripBridge
