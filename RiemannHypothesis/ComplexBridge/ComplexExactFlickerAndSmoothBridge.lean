module

public import Topologies.ComplexExtensionTopology
public import PrimePulseGenerator.FTDMPrimeSourceGenerator
public import FlickerWaveform.SignedExactFlicker
public import LimitsAndBounds.LPFownershipRules
public import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge

@[expose] public section

open Complex Filter Topology
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers
  (isqrtExec isqrtExec_eq_sqrt)
open ExactFlickerTheorem.Topologies.GeometricTopologies
  (composite_minFac_le_isqrtExec)
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
  (signedComplexGridEmbed signedComplexGridEmbed_re_im)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
  (wavesetPlacementMonomial offsetFromLPF)
open ExactFlickerTheorem.FlickerWaveform.SignedExactFlicker
  (SignedExactFlickerPoint signedExactFlickerPointOf signedPulseGridFlickerPoly
   signedQuotientZoneFlickerPoly signedPulseGridFlickerPoly_eq_signedQuotientZoneFlickerPoly
   signedExactFlickerPoint_reconstruct_and_rehydrate signedExactFlickerPoint_neg_reflection)
open ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules (lpfOf)
open ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
  (primorialProdNat smallOmega_le_of_lt_primorial_succ LPFGPFHistoryAccounting
   readLPFGPFHistoryAccounting lpfGPFHistoryAccounting_conservation
   historySurplus_eq_zero_iff_no_alt_history)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  (ofmSignedThetaWave parityThetaKernel parityThetaKernel_principal_eq_jacobiTheta)

/-!
# Module `#157` — `RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge`

Quarantined Stage 10 (`ComplexBridge`, `quarantined_rc = true`) complex bridge for `#043`/`#153`
`SignedExactFlicker`, carrying:
1. Direct `ℂ` lift `evalComplexWaveSetPoly` of bilateral WaveSet Pulse-Grid = Quotient-Zone polynomials
   plus `(q, x) = (z^A, z)` monomial reconstruction preserving `#155` `LPFGPFHistoryAccounting`;
2. Smooth Flicker `k`-power dilation law on `#043`/`#153` species channels (`((n^k : ℕ) : ℂ)^(-s) = n^(-k s)`);
3. Direct bilateral signed WaveSet partial theta sum `signedFlickerThetaPartialSum` and cosine/sine
   folding onto `#122` `ofmSignedThetaWave` and `parityThetaKernel`.
-/

-- ============================================================================
-- SECTION 1: COMPLEX LIFT OF `#043` / `#153` SIGNED EXACT-FLICKER WAVESETS
-- ============================================================================

/-- Embeds a signed ExactFlicker coordinate point `(t_wave, r_slot)` onto `ℂ` via `#015`. -/
noncomputable def complexGridPointOfFlicker {A : ℕ} (pt : SignedExactFlickerPoint A) : ℂ :=
  signedComplexGridEmbed pt.grid.t_wave (pt.grid.r_slot : ℤ)

/-- Complex evaluation of a 2-variable WaveSet polynomial `P(q, x) ∈ ℚ[x][q]` at `(q, x) ∈ ℂ × ℂ`. -/
noncomputable def evalComplexWaveSetPoly (P : Polynomial (Polynomial ℚ)) (q x : ℂ) : ℂ :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom (Rat.castHom ℂ) x) q P

theorem evalComplexWaveSetPoly_wavesetPlacementMonomial
    (A n : ℕ) (w : ℕ → ℚ) (q x : ℂ) :
    evalComplexWaveSetPoly (wavesetPlacementMonomial A n w) q x =
      (w n : ℂ) * q ^ (n / A) * x ^ (n % A) := by
  unfold evalComplexWaveSetPoly wavesetPlacementMonomial
  rw [Polynomial.eval₂_monomial]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Rat.coe_castHom]
  ring

/-- **Complex Transport of `#153` Bilateral Grid = Quotient-Zone Equivalence (`#043` in `ℂ`):** -/
theorem complexPulseGridFlicker_eq_complexQuotientZoneFlicker
    (sp : ExactSpecies14) (hsp : sp ≠ .UNIT) (w : ℤ → ℚ)
    {A W U : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) (q x : ℂ) :
    evalComplexWaveSetPoly (signedPulseGridFlickerPoly sp w A W U).1 q x =
      evalComplexWaveSetPoly (signedQuotientZoneFlickerPoly sp w A W U).1 q x ∧
    evalComplexWaveSetPoly (signedPulseGridFlickerPoly sp w A W U).2 q x =
      evalComplexWaveSetPoly (signedQuotientZoneFlickerPoly sp w A W U).2 q x := by
  have heq := signedPulseGridFlickerPoly_eq_signedQuotientZoneFlickerPoly sp hsp w (U := U) hA hW hdvd
  exact ⟨congrArg (fun P => evalComplexWaveSetPoly P.1 q x) heq,
    congrArg (fun P => evalComplexWaveSetPoly P.2 q x) heq⟩

/-- **Lossless WaveSet Dirichlet Specialization `(q, x) = (z^A, z)` with `#155` Depth/History Carrier:** -/
theorem complexExactFlicker_dirichlet_monomial_specialization
    {A n k : ℕ} (hA : 1 ≤ A) (hn : 1 ≤ n) (hlt : n < primorialProdNat (k + 1))
    (w : ℕ → ℚ) (z : ℂ) :
    evalComplexWaveSetPoly (wavesetPlacementMonomial A n w) (z ^ A) z =
      (w n : ℂ) * z ^ n ∧
    (readLPFGPFHistoryAccounting n).omegaCount ≤ k ∧
    (signedExactFlickerPointOf A (n : ℤ)).grid.t_wave = ((n / A : ℕ) : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evalComplexWaveSetPoly_wavesetPlacementMonomial, ← pow_mul, mul_assoc, ← pow_add,
      Nat.div_add_mod n A]
  · exact smallOmega_le_of_lt_primorial_succ hn hlt
  · exact (Topologies.SignedCoordinateGridTopology.toSignedGridCoord_nonneg_compat hA n).1

-- ============================================================================
-- SECTION 2: SMOOTH FLICKER `k`-POWER DILATION & SIGNED THETA FOLDING
-- ============================================================================

/-- Finite Smooth Flicker Dirichlet channel sum over species `sp` with `k`-power dilation `n^k`. -/
noncomputable def smoothFlickerDirichletSum
    (sp : ExactSpecies14) (w : ℕ → ℂ) (k U : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ (Finset.Icc 2 U).filter (fun n => exactSpeciesOf n = sp),
    w n * ((n ^ k : ℕ) : ℂ) ^ (-s)

/-- **Smooth Flicker `k`-Power Dilation Law (`((n^k : ℕ) : ℂ)^(-s) = n^(-k * s)`):** -/
theorem smoothFlicker_kPower_dilation_eq
    (sp : ExactSpecies14) (w : ℕ → ℂ) (k U : ℕ) (s : ℂ) :
    smoothFlickerDirichletSum sp w k U s =
      smoothFlickerDirichletSum sp w 1 U ((k : ℂ) * s) := by
  unfold smoothFlickerDirichletSum
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hnk_ne : ((n : ℝ) ^ k : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_ne_zero.mpr hnk_pos.ne'
  have hn1_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hcast_nk : ((n ^ k : ℕ) : ℂ) = (((n : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  have hcast_n : ((n ^ 1 : ℕ) : ℂ) = ((n : ℝ) : ℂ) := by push_cast; simp
  rw [hcast_nk, hcast_n]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnk_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hnk_pos.le, ← Complex.ofReal_log hn_pos.le, Real.log_pow]
  congr 1
  congr 1
  push_cast
  ring

/-- Bilateral finite WaveSet truncation of `#122` `ofmSignedThetaWave` over `n ∈ [-N, N]`. -/
noncomputable def signedFlickerThetaPartialSum
    (q : ℕ) (χ : ℤ → ℤ) (N : ℕ) (t : ℝ) (θ : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (χ n : ℂ) * Complex.exp
      (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)

private theorem sum_Icc_neg_pos (N : ℕ) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n) =
      f 0 + ∑ m ∈ Finset.Icc 1 N, (f (m : ℤ) + f (-(m : ℤ))) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hkp : (↑(k + 1) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
    have hsplit : Finset.Icc (-(↑(k + 1) : ℤ)) (↑(k + 1) : ℤ) =
        insert (-(↑(k + 1) : ℤ)) (insert (↑(k + 1) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, hkp]
      constructor
      · intro ⟨hlo, hhi⟩
        by_cases hm : n = -((k : ℤ) + 1)
        · exact Or.inl hm
        · by_cases hp : n = (k : ℤ) + 1
          · exact Or.inr (Or.inl hp)
          · have hlo' : -(k : ℤ) ≤ n := by
              have hlt := Int.add_one_le_of_lt (lt_of_le_of_ne hlo (fun h => hm h.symm))
              linarith
            have hhi' : n ≤ (k : ℤ) := Int.le_of_lt_add_one (lt_of_le_of_ne hhi hp)
            exact Or.inr (Or.inr ⟨hlo', hhi'⟩)
      · rintro (rfl | rfl | ⟨hlo, hhi⟩)
        · exact ⟨le_rfl, by linarith⟩
        · exact ⟨by linarith, le_rfl⟩
        · exact ⟨by linarith, by linarith⟩
    have hnot1 : (-(↑(k + 1) : ℤ)) ∉ insert (↑(k + 1) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, hkp]
      rintro (heq | ⟨hlo, _⟩) <;> linarith
    have hnot2 : (↑(k + 1) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      simp only [Finset.mem_Icc, hkp]
      intro ⟨_, hhi⟩; linarith
    have hnat : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨h1, hm⟩
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt⟩
      · rintro (rfl | ⟨h1, hmk⟩)
        · exact ⟨Nat.succ_pos k, le_rfl⟩
        · exact ⟨h1, hmk.trans (Nat.le_succ k)⟩
    have hnot_nat : k + 1 ∉ Finset.Icc 1 k := by
      rw [Finset.mem_Icc]; intro ⟨_, hle⟩; linarith
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, hnat, Finset.sum_insert hnot_nat]
    ring

/-- **Bilateral Signed WaveSet Folding into Even Cosine / Odd Sine OFM Theta Sums (`#122`):** -/
theorem signedFlickerThetaPartialSum_pair_fold
    (q : ℕ) (χ : ℤ → ℤ) (N : ℕ) (t : ℝ) (θ : ℂ) :
    ((∀ n : ℤ, χ (-n) = χ n) →
      signedFlickerThetaPartialSum q χ N t θ =
        (χ 0 : ℂ) +
          ∑ m ∈ Finset.Icc 1 N,
            (χ (m : ℤ) : ℂ) *
              Complex.exp (-((Real.pi : ℂ) * ((m : ℂ)) ^ 2 * (t : ℂ) / (q : ℂ))) *
              (2 * Complex.cos ((m : ℂ) * θ))) ∧
    ((∀ n : ℤ, χ (-n) = -χ n) →
      signedFlickerThetaPartialSum q χ N t θ =
        ∑ m ∈ Finset.Icc 1 N,
          (χ (m : ℤ) : ℂ) *
            Complex.exp (-((Real.pi : ℂ) * ((m : ℂ)) ^ 2 * (t : ℂ) / (q : ℂ))) *
            (2 * Complex.I * Complex.sin ((m : ℂ) * θ))) := by
  constructor
  · intro heven
    unfold signedFlickerThetaPartialSum
    rw [sum_Icc_neg_pos N _]
    have h0 : (χ 0 : ℂ) * Complex.exp (-((Real.pi : ℂ) * ((0 : ℤ) : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) +
        Complex.I * ((0 : ℤ) : ℂ) * θ) = (χ 0 : ℂ) := by
      simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [heven (m : ℤ)]
    have hcos : Complex.exp (Complex.I * (m : ℂ) * θ) + Complex.exp (-(Complex.I * (m : ℂ) * θ)) =
        2 * Complex.cos ((m : ℂ) * θ) := by
      rw [Complex.cos, show ((m : ℂ) * θ) * Complex.I = Complex.I * (m : ℂ) * θ by ring,
        show -((m : ℂ) * θ) * Complex.I = -(Complex.I * (m : ℂ) * θ) by ring]
      ring
    have hexp_p : Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) +
          Complex.I * (m : ℂ) * θ) =
        Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * θ) := Complex.exp_add _ _
    have hexp_m : Complex.exp (-((Real.pi : ℂ) * (-(m : ℂ)) ^ 2 * (t : ℂ) / (q : ℂ)) +
          Complex.I * (-(m : ℂ)) * θ) =
        Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) *
          Complex.exp (-(Complex.I * (m : ℂ) * θ)) := by
      rw [neg_sq]
      rw [show Complex.I * (-(m : ℂ)) * θ = -(Complex.I * (m : ℂ) * θ) by ring]
      exact Complex.exp_add _ _
    simp only [Int.cast_natCast, Int.cast_neg]
    rw [hexp_p, hexp_m, ← mul_add, ← mul_add, ← mul_assoc, hcos]
  · intro hodd
    unfold signedFlickerThetaPartialSum
    rw [sum_Icc_neg_pos N _]
    have hχ0 : χ 0 = 0 := by
      have h := hodd 0
      rw [neg_zero] at h
      linarith
    have h0 : (χ 0 : ℂ) * Complex.exp (-((Real.pi : ℂ) * ((0 : ℤ) : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) +
        Complex.I * ((0 : ℤ) : ℂ) * θ) = 0 := by
      rw [hχ0]; simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hodd (m : ℤ)]
    have hsin : Complex.exp (Complex.I * (m : ℂ) * θ) - Complex.exp (-(Complex.I * (m : ℂ) * θ)) =
        2 * Complex.I * Complex.sin ((m : ℂ) * θ) := by
      rw [Complex.sin, show -((m : ℂ) * θ) * Complex.I = -(Complex.I * (m : ℂ) * θ) by ring,
        show ((m : ℂ) * θ) * Complex.I = Complex.I * (m : ℂ) * θ by ring]
      have hrew :
          2 * Complex.I * ((Complex.exp (-(Complex.I * (m : ℂ) * θ)) -
              Complex.exp (Complex.I * (m : ℂ) * θ)) * Complex.I / 2) =
            (Complex.I * Complex.I) * (Complex.exp (-(Complex.I * (m : ℂ) * θ)) -
              Complex.exp (Complex.I * (m : ℂ) * θ)) := by ring
      rw [hrew, Complex.I_mul_I]
      ring
    have hexp_p : Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) +
          Complex.I * (m : ℂ) * θ) =
        Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * θ) := Complex.exp_add _ _
    have hexp_m : Complex.exp (-((Real.pi : ℂ) * (-(m : ℂ)) ^ 2 * (t : ℂ) / (q : ℂ)) +
          Complex.I * (-(m : ℂ)) * θ) =
        Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) *
          Complex.exp (-(Complex.I * (m : ℂ) * θ)) := by
      rw [neg_sq]
      rw [show Complex.I * (-(m : ℂ)) * θ = -(Complex.I * (m : ℂ) * θ) by ring]
      exact Complex.exp_add _ _
    simp only [Int.cast_natCast, Int.cast_neg]
    rw [hexp_p, hexp_m]
    calc (χ (m : ℤ) : ℂ) *
            (Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) *
              Complex.exp (Complex.I * (m : ℂ) * θ)) +
          -(χ (m : ℤ) : ℂ) *
            (Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) *
              Complex.exp (-(Complex.I * (m : ℂ) * θ)))
        = (χ (m : ℤ) : ℂ) *
            Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) *
            (Complex.exp (Complex.I * (m : ℂ) * θ) - Complex.exp (-(Complex.I * (m : ℂ) * θ))) := by ring
      _ = (χ (m : ℤ) : ℂ) *
            Complex.exp (-((Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) *
            (2 * Complex.I * Complex.sin ((m : ℂ) * θ)) := by rw [hsin]

-- ============================================================================
-- SECTION 3: GLOBAL `#122` THETA LIMIT & RELATIVE-TO-OWNER EXACT SPECIES DECOMP
-- ============================================================================

private theorem summable_nat_exp_neg_quad {a b : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2 + b * (n : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|b| + 1) / a)
  have hgeo : Summable (fun n : ℕ => (Real.exp (-1)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have htail : Summable (fun n : ℕ =>
      Real.exp (-a * ((n + N₀ : ℕ) : ℝ) ^ 2 + b * ((n + N₀ : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeo
    set m : ℝ := ((n + N₀ : ℕ) : ℝ)
    have hm_ge : (N₀ : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith
    have ham : |b| + 1 ≤ a * m := by
      have h1 : |b| + 1 < (N₀ : ℝ) * a := (div_lt_iff₀ ha).mp hN₀
      nlinarith
    have hbm : b * m ≤ |b| * m := mul_le_mul_of_nonneg_right (le_abs_self b) (Nat.cast_nonneg _)
    have hm_pos : 0 ≤ m := Nat.cast_nonneg _
    have hnm : (n : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith
    have hexp : -a * m ^ 2 + b * m ≤ -(n : ℝ) := by nlinarith
    calc Real.exp (-a * m ^ 2 + b * m)
        ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr hexp
      _ = (Real.exp (-1)) ^ n := by rw [← Real.exp_natCast_mul]; congr 1; ring
  exact (summable_nat_add_iff N₀).mp htail

private theorem summable_ofmSignedTheta_term
    {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t) (θ : ℂ)
    (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
    Summable (fun n : ℤ => (χ n : ℂ) *
      Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)) := by
  obtain ⟨C, hC⟩ := h_bdd
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have ha : 0 < Real.pi * t / (q : ℝ) := div_pos (mul_pos Real.pi_pos ht) (by exact_mod_cast hq)
  have hmaj_nat : Summable (fun n : ℕ =>
      C * Real.exp (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + ‖θ‖ * (n : ℝ))) :=
    (summable_nat_exp_neg_quad (a := Real.pi * t / (q : ℝ)) (b := ‖θ‖) ha).mul_left C
  have hmaj_int : Summable (fun n : ℤ =>
      C * Real.exp (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + ‖θ‖ * |(n : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hmaj_nat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
      hmaj_nat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩
  refine Summable.of_norm_bounded hmaj_int fun n => ?_
  rw [norm_mul, Complex.norm_intCast, Complex.norm_exp, Complex.add_re]
  have hre1 : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))).re =
      -(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 := by
    have hcast : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) =
        ((-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hre2 : (Complex.I * (n : ℂ) * θ).re ≤ ‖θ‖ * |(n : ℝ)| := by
    calc (Complex.I * (n : ℂ) * θ).re ≤ ‖Complex.I * (n : ℂ) * θ‖ := Complex.re_le_norm _
      _ = ‖θ‖ * |(n : ℝ)| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_comm]
  rw [hre1]
  exact mul_le_mul (hC n) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hC_nn

/-- **Global ExactFlicker Limit to `#122` OFM Theta Wave & Jacobi Theta (`ESB-04` Closure):**
    Connects finite bilateral `signedFlickerThetaPartialSum` (`[-N, N]`) as `N → ∞` directly to
    `#122`'s `ofmSignedThetaWave`, `parityThetaKernel`, and Mathlib's `jacobiTheta`. -/
theorem signedFlickerThetaPartialSum_tendsto_ofmSignedThetaWave
    {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t) (θ : ℂ)
    (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
    Filter.Tendsto (fun N : ℕ => signedFlickerThetaPartialSum q χ N t θ) Filter.atTop
      (nhds (ofmSignedThetaWave q χ t θ)) ∧
    Filter.Tendsto (fun N : ℕ => signedFlickerThetaPartialSum q χ N t 0) Filter.atTop
      (nhds (parityThetaKernel q χ .even0 t)) ∧
    Filter.Tendsto (fun N : ℕ => signedFlickerThetaPartialSum 1 (fun _ => 1) N t 0) Filter.atTop
      (nhds (jacobiTheta (Complex.I * (t : ℂ)))) := by
  have h_cof : Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun N hN => Finset.subset_iff.mpr fun z hz => Finset.mem_Icc.mpr ?_⟩
    have hle_nat : z.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hz).trans hN
    have hle_int : (z.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hle_nat
    have hz_abs : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
    exact ⟨by linarith [neg_le_abs z], by linarith [le_abs_self z]⟩
  have h_sumθ := summable_ofmSignedTheta_term hq ht θ h_bdd
  have h_sum0 := summable_ofmSignedTheta_term hq ht 0 h_bdd
  have h_sum1 := summable_ofmSignedTheta_term (q := 1) le_rfl (χ := fun _ => 1) ht 0
    ⟨1, fun _ => by simp⟩
  have h_eq0 : ofmSignedThetaWave q χ t 0 = parityThetaKernel q χ .even0 t := by
    unfold ofmSignedThetaWave parityThetaKernel
    refine tsum_congr fun n => ?_
    simp
  have h_eq1 : ofmSignedThetaWave 1 (fun _ => 1) t 0 = jacobiTheta (Complex.I * (t : ℂ)) := by
    rw [← parityThetaKernel_principal_eq_jacobiTheta ht]
    unfold ofmSignedThetaWave parityThetaKernel
    refine tsum_congr fun n => ?_
    simp
  refine ⟨h_sumθ.hasSum.comp h_cof, ?_, ?_⟩
  · rw [← h_eq0]; exact h_sum0.hasSum.comp h_cof
  · rw [← h_eq1]; exact h_sum1.hasSum.comp h_cof

/-- Exact local composite fiber placed relative to its unique LPF prime owner `p ≤ ⌊√U⌋`. -/
def ownerRelativeCompositeFiber (p U : ℕ) : Finset ℕ :=
  (Finset.Icc 2 U).filter (fun n => ¬ Nat.Prime n ∧ lpfOf n = p)

/-- **Exact Species Relative-to-Prime-Owner Global Smooth Flicker Decomposition (`ESB-05` Closure):**
    Every composite in `[2, U]` is placed canonically at `p + offsetFromLPF n` relative to its
    unique deterministic prime owner `p ∈ derivedGeneratorFinset (isqrtExec U)`, with `#155` LPF
    conservation `A.lpf * A.lpfCof = n`, disjoint partition of `[2, U]`, and `k`-power dilation. -/
theorem smoothFlicker_ownerRelative_exactSpecies_decomp
    (w : ℕ → ℂ) (k U : ℕ) (s : ℂ) :
    (∀ p n : ℕ, n ∈ ownerRelativeCompositeFiber p U →
      p ∈ derivedGeneratorFinset (isqrtExec U) ∧
      p + offsetFromLPF n = n ∧
      p ∣ offsetFromLPF n ∧
      (readLPFGPFHistoryAccounting n).lpf * (readLPFGPFHistoryAccounting n).lpfCof = n) ∧
    (∑ n ∈ Finset.Icc 2 U, w n * ((n ^ k : ℕ) : ℂ) ^ (-s)) =
      (∑ p ∈ derivedGeneratorFinset U, w p * ((p ^ k : ℕ) : ℂ) ^ (-s)) +
      ∑ p ∈ derivedGeneratorFinset (isqrtExec U),
        ∑ n ∈ ownerRelativeCompositeFiber p U,
          w (p + offsetFromLPF n) *
            ((((p + offsetFromLPF n) ^ k : ℕ) : ℂ)) ^ (-s) := by
  have hfiber : ∀ p n : ℕ, n ∈ ownerRelativeCompositeFiber p U →
      p ∈ derivedGeneratorFinset (isqrtExec U) ∧
      p + offsetFromLPF n = n ∧
      p ∣ offsetFromLPF n ∧
      (readLPFGPFHistoryAccounting n).lpf * (readLPFGPFHistoryAccounting n).lpfCof = n := by
    intro p n hn
    obtain ⟨hnI, hnp, hlpf⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn2, hnU⟩ := Finset.mem_Icc.mp hnI
    have hp_pr : Nat.Prime p := hlpf ▸ Nat.minFac_prime (by linarith)
    have hsqrt_le : p ≤ isqrtExec U := by
      have h1 := (composite_minFac_le_isqrtExec hn2 hnp).2
      have hlpf' : n.minFac = p := hlpf
      rw [hlpf', isqrtExec_eq_sqrt] at h1
      rw [isqrtExec_eq_sqrt]
      exact h1.trans (Nat.sqrt_le_sqrt hnU)
    have hp_le_n : p ≤ n := hlpf ▸ Nat.minFac_le (by linarith)
    have hadd : p + offsetFromLPF n = n := by
      unfold offsetFromLPF
      rw [← hlpf]
      exact Nat.add_sub_cancel' (hlpf ▸ hp_le_n)
    have hdvd : p ∣ offsetFromLPF n := by
      unfold offsetFromLPF
      rw [← hlpf]
      exact Nat.dvd_sub (Nat.minFac_dvd n) (dvd_refl n.minFac)
    refine ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨hsqrt_le, hp_pr⟩, hadd, hdvd,
      (lpfGPFHistoryAccounting_conservation hn2).1⟩
  refine ⟨hfiber, ?_⟩
  let g : ℕ → ℂ := fun n => w n * ((n ^ k : ℕ) : ℂ) ^ (-s)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 U) Nat.Prime g
  have hp_set : (Finset.Icc 2 U).filter Nat.Prime = derivedGeneratorFinset U := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_derivedGeneratorFinset_iff_prime]
    exact ⟨fun ⟨⟨_, hpU⟩, hp⟩ => ⟨hpU, hp⟩, fun ⟨hpU, hp⟩ => ⟨⟨hp.two_le, hpU⟩, hp⟩⟩
  have hmaps : Set.MapsTo lpfOf (↑((Finset.Icc 2 U).filter (fun n => ¬ Nat.Prime n)))
      (↑(derivedGeneratorFinset (isqrtExec U))) := by
    intro n hn
    obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
    obtain ⟨hn2, hnU⟩ := Finset.mem_Icc.mp hnI
    have hpr : Nat.Prime (lpfOf n) := Nat.minFac_prime (by linarith)
    have hle : lpfOf n ≤ isqrtExec U := by
      have h1 := (composite_minFac_le_isqrtExec hn2 hnp).2
      change n.minFac ≤ isqrtExec U
      rw [isqrtExec_eq_sqrt] at h1 ⊢
      exact h1.trans (Nat.sqrt_le_sqrt hnU)
    exact Finset.mem_coe.mpr (mem_derivedGeneratorFinset_iff_prime.mpr ⟨hle, hpr⟩)
  have hcomp_eq :
      (∑ n ∈ (Finset.Icc 2 U).filter (fun n => ¬ Nat.Prime n), g n) =
      ∑ p ∈ derivedGeneratorFinset (isqrtExec U),
        ∑ n ∈ ownerRelativeCompositeFiber p U,
          w (p + offsetFromLPF n) * ((((p + offsetFromLPF n) ^ k : ℕ) : ℂ)) ^ (-s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.Icc 2 U).filter (fun n => ¬ Nat.Prime n))
      (t := derivedGeneratorFinset (isqrtExec U)) (g := lpfOf) hmaps g]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hfil : ((Finset.Icc 2 U).filter (fun n => ¬ Nat.Prime n)).filter (fun n => lpfOf n = p) =
        ownerRelativeCompositeFiber p U := by
      unfold ownerRelativeCompositeFiber
      rw [Finset.filter_filter]
    rw [hfil]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hadd := (hfiber p n hn).2.1
    dsimp only [g]
    rw [hadd]
  rw [← hsplit, hp_set, hcomp_eq]

end

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge
