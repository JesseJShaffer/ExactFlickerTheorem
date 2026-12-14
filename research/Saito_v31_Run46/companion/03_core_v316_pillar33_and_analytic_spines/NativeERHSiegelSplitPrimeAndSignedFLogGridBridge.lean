module

public import RiemannHypothesis.Research.AllConductorSplitPrimeWindowAndHarmonicFloorBridge
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
public import RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge
public import Topologies.EuclideanFractionSignatures
public import FlickerWaveform.EuclideanAnchorBridge
public import RiemannHypothesis.Research.AlgebraicCompletionQAMAndLemniscateSwitchBridge
public import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.NativeERHSiegelSplitPrimeAndSignedFLogGridBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (splitPrimeCountUpTo lighthouseCoprimeSlots)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllConductorSplitPrimeWindowAndHarmonicFloorBridge
  (splitWindowPrimes allConductor_splitPrime_card_floor_ge_8192 allConductor_splitPrime_harmonic_floor_ge_8192)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (EffectiveSplitPrimeDensityContract conditional_no_siegel_zero_of_split_prime_supply)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation (lighthouse_mirror_dipole_sum_zero)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge
  (WaveShearCharCarrier anchoredWavePrefixSum anchoredWaveTailSum
    waveShearCharCarrier_eval_eq_cardinal anchored_prefix_tail_bisection_exact anchored_waveTail_dft_zero_phase_leakage)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge (mkTDMBurauWaveShearWitness)
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (RationalPincer factorialAnchor factorialAnchor_prod factorialUnitPincer pincerWidthQ ef25_factorial_tail_pincer)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (lcmAnchorNat lcmAnchorNat_pos lcmAnchorSeq lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm)
open ExactFlickerTheorem.RiemannHypothesis.Research.AlgebraicCompletionQAMAndLemniscateSwitchBridge
  (eisensteinCubeRoot eisenstein_threeStep_and_conjugate_completion_clock)
open ExactFlickerTheorem.RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge (fussCatalanSolver)
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
  (flog_withinWave_log_decomp fussCatalan_three_real_roots_strict_order reciprocal_cubic_chart_kills_quad)

/-!
# Run 23 `24-M6` — Native ERH Siegel Split-Prime Discharge, Wave-Shear Anchor Weld, Signed FLog & Eisenstein Cubic Clock
1. `19-M4 → #123` unconditional all-conductor (`D ≥ 8192`) supply discharge eliminating `h_supply`;
2. `#150/#151 → #121/#159` bilateral Wave-Shear anchor weld on `N!` and `lcmAnchorNat B` with `#150.RationalPincer` mirror dipoles;
3. Branch-cut-free `!0`-reflected `FLog` decomposition (`23-M3`) & inductive `Real.Gamma` negative-arch sign alternation;
4. `23-M3` Fuss–Catalan 3-root order + reciprocal cubic chart ↔ opposite-sign grid pockets (`Q2/Q4`) & `16-M1` Eisenstein clock.
-/

-- Section 1: Native ERH `19-M4 → #123` Unconditional All-Conductor Siegel Supply Discharge

/-- Any `χ : ℕ → ℤ` taking value `1` on `splitWindowPrimes D` inherits `19-M4`'s count inside
    `#119`'s `splitPrimeCountUpTo χ (D ^ 6)`. -/
theorem splitWindowPrimes_card_le_splitPrimeCountUpTo {D : ℕ} {χ : ℕ → ℤ}
    (hχ_split : ∀ p ∈ splitWindowPrimes D, χ p = 1) :
    (splitWindowPrimes D).card ≤ splitPrimeCountUpTo χ (D ^ 6) := by
  unfold splitPrimeCountUpTo
  refine Finset.card_le_card fun p hp => ?_
  have hf := Finset.mem_filter.mp hp; have hoo := Finset.mem_Ioo.mp hf.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.1.two_le, le_of_lt hoo.2⟩, hf.2.1, hχ_split p hp⟩

/-- **Unconditional All-Conductor Supply Discharge (`19-M4 → #123`, `D ≥ 8192`):**
    Discharges `#123.EffectiveSplitPrimeDensityContract χ (D ^ 6)` at `D ^ 2 / 1600` and
    `D ^ 2 / 1600 + 1`, preserving `(D : ℝ) ^ 2 / 1600` and `19-M4`'s harmonic floor. -/
theorem allConductor_splitPrime_discharges_siegel_supply_contract
    (D : ℕ) (hD : 8192 ≤ D)
    (hsqf : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D)
    (χ : ℕ → ℤ) (hχ_split : ∀ p ∈ splitWindowPrimes D, χ p = 1) :
    EffectiveSplitPrimeDensityContract χ (D ^ 6) (D ^ 2 / 1600) ∧
    EffectiveSplitPrimeDensityContract χ (D ^ 6) (D ^ 2 / 1600 + 1) ∧
    (D : ℝ) ^ 2 / 1600 < (splitPrimeCountUpTo χ (D ^ 6) : ℝ) ∧
    1 / (18720 * (D : ℝ) ^ 3) < ∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ) := by
  have hcard_lt := allConductor_splitPrime_card_floor_ge_8192 D hD hsqf
  have hharm := allConductor_splitPrime_harmonic_floor_ge_8192 D hD hsqf
  have hle_cntR : ((splitWindowPrimes D).card : ℝ) ≤ (splitPrimeCountUpTo χ (D ^ 6) : ℝ) := by
    exact_mod_cast splitWindowPrimes_card_le_splitPrimeCountUpTo hχ_split
  have hreal_gt : (D : ℝ) ^ 2 / 1600 < (splitPrimeCountUpTo χ (D ^ 6) : ℝ) := lt_of_lt_of_le hcard_lt hle_cntR
  have hdiv_le : ((D ^ 2 / 1600 : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 / 1600 := by
    have hR : ((D ^ 2 / 1600 : ℕ) : ℝ) * 1600 ≤ (D : ℝ) ^ 2 := by exact_mod_cast Nat.div_mul_le_self (D ^ 2) 1600
    linarith
  have hnat_lt : D ^ 2 / 1600 < splitPrimeCountUpTo χ (D ^ 6) := by exact_mod_cast lt_of_le_of_lt hdiv_le hreal_gt
  have hsucc_le : D ^ 2 / 1600 + 1 ≤ splitPrimeCountUpTo χ (D ^ 6) := Nat.succ_le_of_lt hnat_lt
  exact ⟨le_trans (Nat.le_succ _) hsucc_le, hsucc_le, hreal_gt, hharm⟩

/-- **All-Conductor Siegel-Zero Exclusion (`D ≥ 8192`, `h_supply` Eliminated):**
    Composes `allConductor_splitPrime_discharges_siegel_supply_contract` with
    `#123.conditional_no_siegel_zero_of_split_prime_supply`, leaving `h_inert_pileup` as the sole
    explicit analytic premise. -/
theorem no_siegel_zero_of_inert_pileup_all_conductors_ge_8192
    (D : ℕ) (hD : 8192 ≤ D)
    (hsqf : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D)
    (χ : ℕ → ℤ) (hχ_split : ∀ p ∈ splitWindowPrimes D, χ p = 1)
    {L_at_beta : ℂ}
    (h_inert_pileup : L_at_beta = 0 → splitPrimeCountUpTo χ (D ^ 6) < D ^ 2 / 1600 + 1) :
    L_at_beta ≠ 0 :=
  conditional_no_siegel_zero_of_split_prime_supply h_inert_pileup
    (allConductor_splitPrime_discharges_siegel_supply_contract D hD hsqf χ hχ_split).2.1

/-- Real-threshold form of `no_siegel_zero_of_inert_pileup_all_conductors_ge_8192`. -/
theorem no_siegel_zero_of_real_inert_pileup_all_conductors_ge_8192
    (D : ℕ) (hD : 8192 ≤ D)
    (hsqf : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D)
    (χ : ℕ → ℤ) (hχ_split : ∀ p ∈ splitWindowPrimes D, χ p = 1)
    {L_at_beta : ℂ}
    (h_inert_pileup : L_at_beta = 0 → (splitPrimeCountUpTo χ (D ^ 6) : ℝ) ≤ (D : ℝ) ^ 2 / 1600) :
    L_at_beta ≠ 0 := by
  refine no_siegel_zero_of_inert_pileup_all_conductors_ge_8192 D hD hsqf χ hχ_split fun h0 => ?_
  have hmulN : splitPrimeCountUpTo χ (D ^ 6) * 1600 ≤ D ^ 2 := by
    exact_mod_cast (by linarith [h_inert_pileup h0] : (splitPrimeCountUpTo χ (D ^ 6) : ℝ) * 1600 ≤ (D : ℝ) ^ 2)
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by norm_num : 0 < 1600)).2 hmulN)

-- Section 2: Native ERH `#150/#151 → #121/#159` Bilateral Wave-Shear Anchor Weld

/-- Additive-DFT `#159.WaveShearCharCarrier` preserving `(t_wave, r_slot, u_cof, rem)`. -/
noncomputable def dftWaveShearCarrier {A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d) :
    WaveShearCharCarrier A d where
  hA := hA; hd := hd
  chi := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (d : ℂ))
  h_periodic := fun x => by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((x + (d : ℤ) : ℤ) : ℂ) / (d : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (d : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [hd_ne]
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Unit `#150.RationalPincer` `[j / L_B, (j + 1) / L_B]` anchored at `#151.lcmAnchorNat B`. -/
def lcmUnitPincer (j : ℤ) (B : ℕ) : RationalPincer where
  loNum := j; loDen := lcmAnchorNat B; hiNum := j + 1; hiDen := lcmAnchorNat B
  hlo := lcmAnchorNat_pos B; hhi := lcmAnchorNat_pos B
  hord := by nlinarith [Int.natCast_nonneg (lcmAnchorNat B)]

/-- Lower, upper, midpoint, and affine coprime-slot embeddings of `#150.RationalPincer` in `ℂ`. -/
noncomputable def pincerLoComplex (I : RationalPincer) : ℂ := ((Rat.divInt I.loNum (I.loDen : ℤ) : ℚ) : ℂ)
noncomputable def pincerHiComplex (I : RationalPincer) : ℂ := ((Rat.divInt I.hiNum (I.hiDen : ℤ) : ℚ) : ℂ)
noncomputable def pincerMidComplex (I : RationalPincer) : ℂ := (pincerLoComplex I + pincerHiComplex I) / 2
noncomputable def pincerSlotComplex (I : RationalPincer) (A u : ℕ) : ℂ :=
  pincerLoComplex I + ((u : ℂ) / (A : ℂ)) * ((pincerWidthQ I : ℚ) : ℂ)

private lemma pincer_hi_sub_lo_eq_width (I : RationalPincer) :
    Rat.divInt I.hiNum (I.hiDen : ℤ) - Rat.divInt I.loNum (I.loDen : ℤ) = pincerWidthQ I := by
  unfold pincerWidthQ
  have hlo : (I.loDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt I.hlo)
  have hhi : (I.hiDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt I.hhi)
  rw [Rat.divInt_eq_div, Rat.divInt_eq_div, Rat.divInt_eq_div]; push_cast; field_simp [hlo, hhi]

private lemma pincerWidthQ_nonneg (I : RationalPincer) : 0 ≤ pincerWidthQ I := by
  unfold pincerWidthQ; rw [Rat.divInt_eq_div]
  exact div_nonneg (by exact_mod_cast sub_nonneg.mpr I.hord) (by positivity)

/-- Exact width `1 / L_B` of `lcmUnitPincer j B`. -/
theorem lcmUnitPincer_width (j : ℤ) (B : ℕ) :
    pincerWidthQ (lcmUnitPincer j B) = Rat.divInt 1 (lcmAnchorNat B : ℤ) := by
  unfold pincerWidthQ lcmUnitPincer; dsimp only
  have hL : (lcmAnchorNat B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lcmAnchorNat_pos B))
  rw [Rat.divInt_eq_div, Rat.divInt_eq_div]; push_cast; field_simp [hL]; ring

/-- Exact zero mirror-dipole sum for any `#150.RationalPincer` embedded on any anchor `A ≥ 3`. -/
theorem pincer_lighthouse_mirror_dipole_sum_zero (I : RationalPincer) {A : ℕ} (hA : 3 ≤ A) :
    (∑ u ∈ lighthouseCoprimeSlots A, (pincerSlotComplex I A u - pincerMidComplex I)) = 0 := by
  have hA_ne : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hA))
  have hdiff : pincerHiComplex I - pincerLoComplex I = ((pincerWidthQ I : ℚ) : ℂ) := by
    unfold pincerHiComplex pincerLoComplex; rw [← Rat.cast_sub, pincer_hi_sub_lo_eq_width I]
  have hmid : pincerMidComplex I = pincerLoComplex I + (1 / 2 : ℂ) * ((pincerWidthQ I : ℚ) : ℂ) := by
    unfold pincerMidComplex; linear_combination (1 / 2 : ℂ) * hdiff
  have hzero0 : (∑ u ∈ lighthouseCoprimeSlots A, ((u : ℂ) - (1 / 2 : ℂ) * (A : ℂ))) = 0 := by
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.cast_zero, zero_add] using
      lighthouse_mirror_dipole_sum_zero (A := A) (j := 0) hA
  have hrew :
      (∑ u ∈ lighthouseCoprimeSlots A, (pincerSlotComplex I A u - pincerMidComplex I)) =
        (((pincerWidthQ I : ℚ) : ℂ) / (A : ℂ)) *
          ∑ u ∈ lighthouseCoprimeSlots A, ((u : ℂ) - (1 / 2 : ℂ) * (A : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    unfold pincerSlotComplex; rw [hmid]; field_simp [hA_ne]; ring
  rw [hrew, hzero0, mul_zero]

/-- **Bilateral Wave-Shear Anchor Weld (`#150/#151 → #121/#159`):**
    Specializes `#159.anchored_prefix_tail_bisection_exact` and
    `#159.anchored_waveTail_dft_zero_phase_leakage` onto `#150.factorialAnchor` (`N!`) and
    `#151.lcmAnchorNat B`, proving exact zero phase leakage for all `2 ≤ d ≤ B` (with full `#013`
    `WaveShearCharCarrier` witnesses) and coupling `#150.RationalPincer` (`pincerWidthQ`) to
    `#121.lighthouse_mirror_dipole_sum_zero`. -/
theorem euclideanAnchor_lcm_factorial_waveShear_bisection_weld
    (N B T j : ℕ) (hN : 3 ≤ N) (hB : 3 ≤ B) (f : ℕ → ℂ) (I : RationalPincer) :
    let A_F := factorialAnchor.prod N
    let A_L := lcmAnchorNat B
    (A_F = Nat.factorial N ∧ 3 ≤ A_F ∧ lcmAnchorSeq.prod B = A_L ∧
      A_L = (Finset.Icc 1 B).lcm id ∧ 3 ≤ A_L) ∧
    (anchoredWavePrefixSum A_F f + anchoredWaveTailSum A_F T f =
        ∑ n ∈ Finset.Ico 1 (A_F * (T + 1)), f n ∧
      anchoredWavePrefixSum A_L f + anchoredWaveTailSum A_L T f =
        ∑ n ∈ Finset.Ico 1 (A_L * (T + 1)), f n) ∧
    (∀ (d : ℕ) (hd2 : 2 ≤ d), d ≤ B →
      let C := dftWaveShearCarrier (lcmAnchorNat_pos B) (le_trans (by norm_num) hd2)
      d ∣ A_L ∧
      anchoredWaveTailSum A_L T (fun n => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ n) = 0 ∧
      anchoredWaveTailSum A_L T (fun n => C.chi (n : ℤ)) = 0 ∧
      ∀ n : ℕ,
        let W := mkTDMBurauWaveShearWitness A_L C.hA d C.hd n
        C.chi (W.cardinal : ℤ) = C.evalOnWitness W ∧
        A_L * W.t_wave + W.r_slot = d * W.u_cof + W.rem) ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ N →
      d ∣ A_F ∧
      anchoredWaveTailSum A_F T (fun n => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ n) = 0) ∧
    (0 ≤ pincerWidthQ I ∧
      pincerWidthQ (factorialUnitPincer (j : ℤ) N) = Rat.divInt 1 (A_F : ℤ) ∧
      pincerWidthQ (lcmUnitPincer (j : ℤ) B) = Rat.divInt 1 (A_L : ℤ) ∧
      (∑ u ∈ lighthouseCoprimeSlots A_F,
        (((j * A_F + u : ℕ) : ℂ) - ((j : ℂ) + (1 / 2 : ℂ)) * (A_F : ℂ))) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots A_L,
        (((j * A_L + u : ℕ) : ℂ) - ((j : ℂ) + (1 / 2 : ℂ)) * (A_L : ℂ))) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots A_F, (pincerSlotComplex I A_F u - pincerMidComplex I)) = 0 ∧
      (∑ u ∈ lighthouseCoprimeSlots A_L, (pincerSlotComplex I A_L u - pincerMidComplex I)) = 0) := by
  dsimp only
  have hF_eq : factorialAnchor.prod N = Nat.factorial N := factorialAnchor_prod N
  have hF3 : 3 ≤ factorialAnchor.prod N := by
    rw [hF_eq]; exact Nat.le_of_dvd (Nat.factorial_pos N) (Nat.dvd_factorial (by norm_num) hN)
  have hL_pair := lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm B
  have hL3 : 3 ≤ lcmAnchorNat B := Nat.le_of_dvd (lcmAnchorNat_pos B)
    (by rw [hL_pair.2]; exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by norm_num, hB⟩))
  have hchi_eq : ∀ {A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d) (n : ℕ),
      (dftWaveShearCarrier hA hd).chi (n : ℤ) =
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ n := fun hA hd n => by
    dsimp only [dftWaveShearCarrier]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  refine ⟨⟨hF_eq, hF3, hL_pair.1, hL_pair.2, hL3⟩,
    ⟨anchored_prefix_tail_bisection_exact (le_trans (by norm_num) hF3) f,
      anchored_prefix_tail_bisection_exact (lcmAnchorNat_pos B) f⟩,
    fun d hd2 hdB => ?_, fun d hd2 hdN => ?_, ?_⟩
  · have hdvd : d ∣ lcmAnchorNat B := by
      rw [hL_pair.2]; exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_trans (by norm_num) hd2, hdB⟩)
    have hzero := anchored_waveTail_dft_zero_phase_leakage hd2 hdvd T
    dsimp only at hzero ⊢
    have hfun : (fun n : ℕ => (dftWaveShearCarrier (lcmAnchorNat_pos B) (le_trans (by norm_num) hd2)).chi (n : ℤ)) =
        fun n : ℕ => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ n :=
      funext fun n => hchi_eq (lcmAnchorNat_pos B) (le_trans (by norm_num) hd2) n
    refine ⟨hdvd, hzero, by rw [hfun]; exact hzero, fun n => ?_⟩
    have hw := waveShearCharCarrier_eval_eq_cardinal
      (dftWaveShearCarrier (lcmAnchorNat_pos B) (le_trans (by norm_num) hd2)) n
    exact ⟨hw.1, hw.2.1⟩
  · have hdvd : d ∣ factorialAnchor.prod N := by
      rw [hF_eq]; exact Nat.dvd_factorial (lt_of_lt_of_le (by norm_num) hd2) hdN
    exact ⟨hdvd, anchored_waveTail_dft_zero_phase_leakage hd2 hdvd T⟩
  · refine ⟨pincerWidthQ_nonneg I, ?_, lcmUnitPincer_width (j : ℤ) B,
      lighthouse_mirror_dipole_sum_zero hF3, lighthouse_mirror_dipole_sum_zero hL3,
      pincer_lighthouse_mirror_dipole_sum_zero I hF3, pincer_lighthouse_mirror_dipole_sum_zero I hL3⟩
    rw [hF_eq]; exact (ef25_factorial_tail_pincer (j : ℤ) N (lt_of_lt_of_le (by norm_num) hN)).1

-- Section 3: Signed / Negative-Arch Companion to `23-M3` `FLog` & `Real.Gamma`

/-- **Branch-Cut-Free `!0`-Reflected Factorial-Band `FLog` Decomposition:**
    For `x ≠ 0` with `N! ≤ |x| < (N + 1)!`, proves branch-cut-free `!0`-reflected decomposition
    and signed within-wave `t + r / N!` splitting matching `23-M3.flog_withinWave_log_decomp`. -/
theorem signed_flog_bangZero_factorial_band_decomp {N : ℕ} {x : ℝ} (hx : x ≠ 0)
    (hlo : (Nat.factorial N : ℝ) ≤ |x|) (hhi : |x| < (Nat.factorial (N + 1) : ℝ)) :
    let A : ℝ := (Nat.factorial N : ℝ)
    Real.log |x| = Real.log A + Real.log (|x| / A) ∧
    Real.log |-x| = Real.log |x| ∧
    (1 : ℝ) ≤ |x| / A ∧ |x| / A < (N : ℝ) + 1 ∧
    Real.log A ≤ Real.log |x| ∧ Real.log |x| < Real.log (Nat.factorial (N + 1) : ℝ) ∧
    (∀ t r : ℝ, |x| = A * t + r →
      Real.log |x| = Real.log A + Real.log (t + r / A) ∧
      Real.log |-x| = Real.log A + Real.log (t + r / A)) ∧
    (∀ t r : ℝ, x = A * t + r →
      (0 < x → Real.log |x| = Real.log A + Real.log (t + r / A)) ∧
      (x < 0 → Real.log |x| = Real.log A + Real.log (-t + (-r) / A))) := by
  dsimp only
  set A : ℝ := (Nat.factorial N : ℝ)
  have hA_pos : 0 < A := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hA_succ : (Nat.factorial (N + 1) : ℝ) = ((N : ℝ) + 1) * A := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  refine ⟨by rw [Real.log_div (ne_of_gt habs_pos) (ne_of_gt hA_pos)]; ring, by rw [abs_neg],
    (one_le_div hA_pos).mpr hlo, (div_lt_iff₀ hA_pos).mpr (by linarith),
    Real.log_le_log hA_pos hlo, Real.log_lt_log habs_pos hhi, fun t r htr => ?_, fun t r htr => ?_⟩
  · have hwav := flog_withinWave_log_decomp hA_pos (by linarith : 0 < A * t + r)
    rw [← htr] at hwav; exact ⟨hwav, by rw [abs_neg]; exact hwav⟩
  · refine ⟨fun hpos => ?_, fun hneg => ?_⟩
    · have heq : |x| = A * t + r := by rw [abs_of_pos hpos, htr]
      simpa only [← heq] using flog_withinWave_log_decomp hA_pos (by linarith : 0 < A * t + r)
    · have heq : |x| = A * (-t) + (-r) := by rw [abs_of_neg hneg, htr]; ring
      simpa only [← heq] using flog_withinWave_log_decomp hA_pos (by linarith : 0 < A * (-t) + (-r))

/-- **Negative-Arch `Real.Gamma` Alternating Sign Law (Pure `k`-Induction, Zero Branch Cuts):**
    For every `k : ℕ` and `x ∈ (-k - 1, -k)`, `0 < (-1)^k * Real.Gamma (x + 1)`. -/
theorem gamma_negative_arch_sign_alternation (k : ℕ) {x : ℝ}
    (hlo : -(k : ℝ) - 1 < x) (hhi : x < -(k : ℝ)) :
    0 < (-1 : ℝ) ^ k * Real.Gamma (x + 1) := by
  induction k generalizing x with
  | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_sub] at hlo
      rw [pow_zero, one_mul]; exact Real.Gamma_pos_of_pos (by linarith)
  | succ m ih =>
      have hlo' : -(m : ℝ) - 1 < x + 1 := by push_cast at hlo; linarith
      have hhi' : x + 1 < -(m : ℝ) := by push_cast at hhi; linarith
      have hx1_neg : x + 1 < 0 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast at hhi; linarith
      have hih := ih hlo' hhi'
      rw [Real.Gamma_add_one (ne_of_lt hx1_neg)] at hih
      have hrew : (-1 : ℝ) ^ m * ((x + 1) * Real.Gamma (x + 1)) =
          (-(x + 1)) * ((-1 : ℝ) ^ (m + 1) * Real.Gamma (x + 1)) := by rw [pow_succ]; ring
      rw [hrew] at hih; nlinarith

/-- Parity readout of `gamma_negative_arch_sign_alternation` paired with `-m` pole convention and `Γ(N + 1) = N!`. -/
theorem gamma_negative_arch_even_odd_and_factorial_poles (m N : ℕ) :
    (∀ x : ℝ, -((2 * m : ℕ) : ℝ) - 1 < x → x < -((2 * m : ℕ) : ℝ) → 0 < Real.Gamma (x + 1)) ∧
    (∀ x : ℝ, -((2 * m + 1 : ℕ) : ℝ) - 1 < x → x < -((2 * m + 1 : ℕ) : ℝ) → Real.Gamma (x + 1) < 0) ∧
    Real.Gamma (-(m : ℝ) - 1 + 1) = 0 ∧
    Real.Gamma ((N : ℝ) + 1) = (Nat.factorial N : ℝ) := by
  refine ⟨fun x hlo hhi => ?_, fun x hlo hhi => ?_, ?_, Real.Gamma_nat_eq_factorial N⟩
  · have h := gamma_negative_arch_sign_alternation (2 * m) hlo hhi
    rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul] at h; exact h
  · have h := gamma_negative_arch_sign_alternation (2 * m + 1) hlo hhi
    rw [pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul] at h; linarith
  · rw [show -(m : ℝ) - 1 + 1 = -(m : ℝ) by ring]; exact Real.Gamma_neg_nat_eq_zero m

-- Section 4: Cubic Solver (`17-M3`/`23-M3`) ↔ Opposite-Sign Grid Pockets (`Q2/Q4`) & `16-M1` Eisenstein Clock

/-- Primary and conjugate Eisenstein Lagrange resolvents built on `16-M1.eisensteinCubeRoot`. -/
noncomputable def eisensteinCubicResolvent₁ (x₁ x₂ x₃ : ℝ) : ℂ :=
  (x₁ : ℂ) + eisensteinCubeRoot * (x₂ : ℂ) + eisensteinCubeRoot ^ 2 * (x₃ : ℂ)
noncomputable def eisensteinCubicResolvent₂ (x₁ x₂ x₃ : ℝ) : ℂ :=
  (x₁ : ℂ) + eisensteinCubeRoot ^ 2 * (x₂ : ℂ) + eisensteinCubeRoot * (x₃ : ℂ)

/-- Exact characterization of opposite-sign real grid pockets (`t * r < 0 ↔ Q2 (-+) ∨ Q4 (+-)`). -/
theorem opposite_sign_pocket_iff_Q2_or_Q4 (t r : ℝ) :
    t * r < 0 ↔ (t < 0 ∧ 0 < r) ∨ (0 < t ∧ r < 0) := mul_neg_iff.trans or_comm

/-- **Cubic Solver ↔ Opposite-Sign Grid Pockets (`Q2/Q4`) & `16-M1` Eisenstein 3-Step Clock Weld:**
    Couples `23-M3.fussCatalan_three_real_roots_strict_order` (`x_low < X₁ < x_high`) and
    `23-M3.reciprocal_cubic_chart_kills_quad` directly to opposite-sign pockets (`t * r < 0`, `p < 0`)
    and `16-M1.eisenstein_threeStep_and_conjugate_completion_clock` (`eisensteinCubeRoot ^ 3 = 1`). -/
theorem cubic_solver_opposite_sign_pocket_eisenstein_clock_weld
    {t r q a₂ a₃ v : ℝ} (htr : t * r < 0) (hdisc : 27 * q ^ 2 + 4 * (t * r) ^ 3 < 0)
    (ha₃ : 0 < a₃) (hv : 1 - (a₂ / (2 * (t * r))) * v ≠ 0) :
    let p := t * r
    let X₁ := fussCatalanSolver (-q / p) (-1 / p)
    let Δ₂ := -4 * p - 3 * X₁ ^ 2
    let x_low := (-X₁ - Real.sqrt Δ₂) / 2
    let x_high := (-X₁ + Real.sqrt Δ₂) / 2
    let b := a₂ / (2 * p); let h := v / (1 - b * v)
    let R₁ := eisensteinCubicResolvent₁ x_low X₁ x_high
    let R₂ := eisensteinCubicResolvent₂ x_low X₁ x_high
    ((t < 0 ∧ 0 < r) ∨ (0 < t ∧ r < 0)) ∧
    (X₁ ^ 2 < -p / 3 ∧ x_low < X₁ ∧ X₁ < x_high ∧
      x_low ^ 3 + p * x_low + q = 0 ∧ X₁ ^ 3 + p * X₁ + q = 0 ∧ x_high ^ 3 + p * x_high + q = 0 ∧
      x_low + X₁ + x_high = 0 ∧ x_low * X₁ + X₁ * x_high + x_high * x_low = p ∧
      x_low * X₁ * x_high = -q) ∧
    (p * h + a₂ * h ^ 2 + a₃ * h ^ 3 = (p * v + (a₃ - p * b ^ 2) * v ^ 3) / (1 - b * v) ^ 3 ∧
      0 < a₃ - p * b ^ 2 ∧ p / (a₃ - p * b ^ 2) < 0) ∧
    (eisensteinCubeRoot ^ 2 + eisensteinCubeRoot + 1 = 0 ∧ eisensteinCubeRoot ^ 3 = 1 ∧
      starRingEnd ℂ R₁ = R₂ ∧ eisensteinCubeRoot ^ 3 * R₁ = R₁ ∧
      R₁ * R₂ = ((-3 * p : ℝ) : ℂ) ∧ Complex.normSq R₁ = -3 * p ∧ 0 < Complex.normSq R₁ ∧
      R₁ + R₂ = 3 * (x_low : ℂ) ∧
      eisensteinCubeRoot ^ 2 * R₁ + eisensteinCubeRoot * R₂ = 3 * (X₁ : ℂ) ∧
      eisensteinCubeRoot * R₁ + eisensteinCubeRoot ^ 2 * R₂ = 3 * (x_high : ℂ) ∧
      R₁ ^ 3 + R₂ ^ 3 = ((-27 * q : ℝ) : ℂ)) := by
  dsimp only
  set p : ℝ := t * r; set X₁ : ℝ := fussCatalanSolver (-q / p) (-1 / p)
  set Δ₂ : ℝ := -4 * p - 3 * X₁ ^ 2
  set x_low : ℝ := (-X₁ - Real.sqrt Δ₂) / 2; set x_high : ℝ := (-X₁ + Real.sqrt Δ₂) / 2
  set b : ℝ := a₂ / (2 * p)
  set R₁ : ℂ := eisensteinCubicResolvent₁ x_low X₁ x_high
  set R₂ : ℂ := eisensteinCubicResolvent₂ x_low X₁ x_high
  obtain ⟨hX1_sq, hlo_lt, hhi_lt, hrt_lo, hrt_mid, hrt_hi⟩ :=
    fussCatalan_three_real_roots_strict_order (p := p) (q := q) htr hdisc
  have hsqΔ : Real.sqrt Δ₂ ^ 2 = Δ₂ := Real.sq_sqrt (by dsimp only [Δ₂]; linarith)
  have hv1 : x_low + X₁ + x_high = 0 := by dsimp only [x_low, x_high]; ring
  have hprod : x_low * x_high = X₁ ^ 2 + p := by
    dsimp only [x_low, x_high]; linear_combination -(1 / 4 : ℝ) * hsqΔ
  have hv2 : x_low * X₁ + X₁ * x_high + x_high * x_low = p := by linear_combination hprod + X₁ * hv1
  have hv3 : x_low * X₁ * x_high = -q := by linear_combination X₁ * hprod + hrt_mid
  have hchart := reciprocal_cubic_chart_kills_quad (a₁ := p) (a₂ := a₂) (a₃ := a₃) (v := v)
    (ne_of_lt htr) hv
  have hc3_pos : 0 < a₃ - p * b ^ 2 := by nlinarith [sq_nonneg b]
  obtain ⟨⟨hmin, hcube, _, hconj, _⟩, _, _, _, _⟩ := eisenstein_threeStep_and_conjugate_completion_clock
  have hRconj : starRingEnd ℂ R₁ = R₂ := by
    dsimp only [R₁, R₂, eisensteinCubicResolvent₁, eisensteinCubicResolvent₂]
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, hconj]
    linear_combination (x_high : ℂ) * eisensteinCubeRoot * hcube
  have hv1C : (x_low : ℂ) + (X₁ : ℂ) + (x_high : ℂ) = 0 := by exact_mod_cast hv1
  have hv2C : (x_low : ℂ) * (X₁ : ℂ) + (X₁ : ℂ) * (x_high : ℂ) + (x_high : ℂ) * (x_low : ℂ) = (p : ℂ) := by
    exact_mod_cast hv2
  have hv3C : (x_low : ℂ) * (X₁ : ℂ) * (x_high : ℂ) = (-q : ℂ) := by exact_mod_cast hv3
  have hRprod : R₁ * R₂ = ((-3 * p : ℝ) : ℂ) := by
    dsimp only [R₁, R₂, eisensteinCubicResolvent₁, eisensteinCubicResolvent₂]; push_cast
    linear_combination
      ((x_low : ℂ) + (X₁ : ℂ) + (x_high : ℂ)) * hv1C - 3 * hv2C +
      ((x_low : ℂ) * (X₁ : ℂ) + (x_low : ℂ) * (x_high : ℂ) + (X₁ : ℂ) * (x_high : ℂ)) * hmin +
      ((X₁ : ℂ) ^ 2 + (x_high : ℂ) ^ 2 + eisensteinCubeRoot * (X₁ : ℂ) * (x_high : ℂ)) * hcube
  have hnormSq : Complex.normSq R₁ = -3 * p :=
    Complex.ofReal_inj.mp (by rw [← Complex.mul_conj, hRconj, hRprod])
  have hdec1 : R₁ + R₂ = 3 * (x_low : ℂ) := by
    dsimp only [R₁, R₂, eisensteinCubicResolvent₁, eisensteinCubicResolvent₂]
    linear_combination ((X₁ : ℂ) + (x_high : ℂ)) * hmin - hv1C
  have hdec2 : eisensteinCubeRoot ^ 2 * R₁ + eisensteinCubeRoot * R₂ = 3 * (X₁ : ℂ) := by
    dsimp only [R₁, R₂, eisensteinCubicResolvent₁, eisensteinCubicResolvent₂]
    linear_combination ((x_low : ℂ) + (x_high : ℂ)) * hmin +
      (2 * (X₁ : ℂ) + (x_high : ℂ) * eisensteinCubeRoot) * hcube - hv1C
  have hdec3 : eisensteinCubeRoot * R₁ + eisensteinCubeRoot ^ 2 * R₂ = 3 * (x_high : ℂ) := by
    dsimp only [R₁, R₂, eisensteinCubicResolvent₁, eisensteinCubicResolvent₂]
    linear_combination ((x_low : ℂ) + (X₁ : ℂ)) * hmin +
      (2 * (x_high : ℂ) + (X₁ : ℂ) * eisensteinCubeRoot) * hcube - hv1C
  have hcubeSum : R₁ ^ 3 + R₂ ^ 3 = ((-27 * q : ℝ) : ℂ) := by
    have hfac : R₁ ^ 3 + R₂ ^ 3 =
        (R₁ + R₂) * (eisensteinCubeRoot ^ 2 * R₁ + eisensteinCubeRoot * R₂) *
          (eisensteinCubeRoot * R₁ + eisensteinCubeRoot ^ 2 * R₂) := by
      linear_combination -(R₁ + R₂) * ((R₁ ^ 2 + R₂ ^ 2) * hcube +
        R₁ * R₂ * (eisensteinCubeRoot * hcube + hmin))
    rw [hfac, hdec1, hdec2, hdec3]; push_cast; linear_combination 27 * hv3C
  exact ⟨(opposite_sign_pocket_iff_Q2_or_Q4 t r).mp htr,
    ⟨hX1_sq, hlo_lt, hhi_lt, hrt_lo, hrt_mid, hrt_hi, hv1, hv2, hv3⟩,
    ⟨hchart, hc3_pos, div_neg_of_neg_of_pos htr hc3_pos⟩,
    ⟨hmin, hcube, hRconj, by rw [hcube, one_mul], hRprod, hnormSq, by linarith,
      hdec1, hdec2, hdec3, hcubeSum⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.NativeERHSiegelSplitPrimeAndSignedFLogGridBridge
