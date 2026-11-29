module

public import Topologies.ModularTopologies
public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
public import LegendreClosure.KorialFTDMFilterBank
public import FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
public import Operations.OMC.SignedOMC5iBER_Arithmetic
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import Operations.OMC.NativeOmegaV4_OSPBridge
public import Goldbach.Research.PairedContinuation.WheelOrthogonalSplitEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.ModularTopologies
  (QRCoordinate qrEncode qrDecode qrDecode_qrEncode qrEncode_injective)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (GaussInt gaussI gaussNormSq chi4Int chi4Int_natCast gaussI_sq gaussI_pow_four
   gauss_mul_re gauss_mul_im gauss_one_re gauss_one_im gauss_neg_re gauss_neg_im)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
  (wOrth localized_window_parseval_qr_tail_parabola)
open ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank
  (wOrthZ wOrthZ_eq_ite_dvd)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
  (chi4BurauParam orthCombWeightInt orthCombWeightInt_nat_compat chi4BurauParam_sq_eq_chi4)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
  (unitCircleRotor unitCircleRotor_period_four unitCircleRotor_normSq_eq_one)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (omega5UP bigOmega5UP omegaQuarterTurnRotor triadicIndexedRotor
   omegaQuarterTurnRotor_eq_triadicIndexedRotor omegaQuarterTurnRotor_sq_eq_liouville_and_mod4)
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge
  (screened_cube_frontier_prime_iff_rotor_im_one rotor_p2_and_sqa_eq_neg_one_real_vs_depth4)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WheelOrthogonalSplitEngine
  (wheelClassSumZ wheelProjZ wheelResidZ wheelResidZ_class_sum_eq_zero
   wheelResidZ_orthogonal_periodic wheelProjZ_orthogonal_wheelResidZ)

/-!
# Stage H3 — OMC Reciprocal Cut-Line, Mode 03 Ramanujan Fold, Local Shift Witness & Rotor Synthesis

Pure discrete (`ℕ / ℤ`, `LAW-4` and `LAW-5` clean) engine welding:
1. **`√N` Reciprocal Cut-Line Quadratic & Zero-Branch `ProperStrike`:**
   - Exact `d₀ * δ` shear cancellation (`reciprocal_shear_d0_delta_cancellation`), multi-ray scaled
     cut-line fan (`multi_ray_scaled_reciprocal_shear_cancellation`), and `secondSquareDisc`
     constant 2nd difference `= 2`.
   - Zero-branch `ProperStrike d N := d ∣ N ∧ d < N`, `#009` `qrEncode` characterization
     (`properStrike_iff_qrEncode`), and `sqrt_quotient_reciprocity`.
2. **Mode 03 Ramanujan Zero-Sum Activation Folding & `#053`/`#125`/`G2.65` Weld:**
   - `mode03_ramanujan_w6_zero_sum_fold`, `w420_kronecker_ramanujan_15_mul_fold`, general `q ≥ 1`
     `mode03_zero_sum_fold`, and `mode03_zero_sum_dc_bias_invariance`.
   - `ramanujanScaledHyperplaneProj` welded to `#053` `wOrth` and `#125` `wOrthZ`, integer
     Parseval conservation (`q^2 ∑ f^2 - q M^2`), exact QR inversion, single-carry homomorphic
     dot equivariance, and `G2.65` `wheelResidZ` zero-sum / DC-bias annihilation bridge.
3. **`O(1)` `localShiftWitness` & Shared-Core Generator Resurrection:**
   - `localShiftWitness`, `localShiftWitness_survives` (`∀ q ≥ 3`),
     `generator_endpoint_survives_physical_iff_not_shared_core`, `quotient_one_dead_zone`,
     and `g4_reciprocal_carry_mirror_law`.
4. **Native Omega v4.0 Rotor Synthesis:**
   - Synthesizes `#136` `unitCircleRotor`, `#146` `omegaQuarterTurnRotor` and `triadicIndexedRotor`,
     `#147` `screened_cube_frontier_prime_iff_rotor_im_one`, and `#133` `chi4BurauParam` square
     sign alignment.
-/

-- ============================================================================
-- SECTION 1: √N RECIPROCAL CUT-LINE QUADRATIC & ZERO-BRANCH PROPER STRIKE
-- ============================================================================

/-- At the `√N` reciprocity cut-line `N = d₀ * Q₀ + r₀` with `Q₀ = d₀ + ε`, any factor pair
    `(p, q) = (d₀ - δ, Q₀ + δ + s)` satisfies the exact Reciprocal Grid Quadratic where the
    `d₀ * δ` cross-terms cancel identically. -/
theorem reciprocal_shear_d0_delta_cancellation
    (N d₀ Q₀ r₀ ε δ s : ℤ)
    (hN : N = d₀ * Q₀ + r₀) (hEps : Q₀ = d₀ + ε)
    (hStrike : (d₀ - δ) * (Q₀ + δ + s) = N) :
    δ ^ 2 + (s + ε) * δ - (d₀ * s - r₀) = 0 := by
  have hPoly : δ ^ 2 + (s + ε) * δ - (d₀ * s - r₀) =
      (d₀ * (d₀ + ε) + r₀) - (d₀ - δ) * ((d₀ + ε) + δ + s) := by ring
  rw [← hEps, ← hN, hStrike, sub_self] at hPoly
  exact hPoly

/-- Multi-Ray Rational Cut-Line Theorem: scaling `N` by a rational ray `a * b` so that
    `(a * b) * N = (b * p) * (a * q)` preserves exact `d_k * δ_k` cancellation and maps the
    Second-Square discriminant to `(a * q - b * p)^2`. -/
theorem multi_ray_scaled_reciprocal_shear_cancellation
    (N a b p q d_k Q_k r_k ε_k δ_k s_k : ℤ)
    (hProd : p * q = N) (hCut : a * b * N = d_k * Q_k + r_k) (hEps : Q_k = d_k + ε_k)
    (hBP : b * p = d_k - δ_k) (hAQ : a * q = Q_k + δ_k + s_k) :
    δ_k ^ 2 + (s_k + ε_k) * δ_k - (d_k * s_k - r_k) = 0 ∧
    (s_k + d_k + Q_k) ^ 2 - 4 * (a * b * N) = (a * q - b * p) ^ 2 := by
  have hScaledStrike : (d_k - δ_k) * (Q_k + δ_k + s_k) = a * b * N := by
    rw [← hBP, ← hAQ, ← hProd]; ring
  refine ⟨reciprocal_shear_d0_delta_cancellation
    (a * b * N) d_k Q_k r_k ε_k δ_k s_k hCut hEps hScaledStrike, ?_⟩
  have hSum : s_k + d_k + Q_k = b * p + a * q := by linarith
  rw [hSum, ← hProd]; ring

/-- Second-Square Timing Chain Discriminant `D(s) = (s + d₀ + Q₀)^2 - 4 * N`. -/
def secondSquareDisc (N d₀ Q₀ s : ℤ) : ℤ := (s + d₀ + Q₀) ^ 2 - 4 * N

/-- Equivalence between the local cut-line discriminant `(s + ε)^2 + 4(d₀ s - r₀)`,
    `secondSquareDisc N d₀ Q₀ s`, and `(q - p)^2`. -/
theorem second_square_timing_chain_identities
    (N d₀ Q₀ r₀ ε s p q : ℤ)
    (hN : N = d₀ * Q₀ + r₀) (hEps : Q₀ = d₀ + ε)
    (hProd : p * q = N) (hs : s = (p + q) - (d₀ + Q₀)) :
    (s + ε) ^ 2 + 4 * (d₀ * s - r₀) = secondSquareDisc N d₀ Q₀ s ∧
    secondSquareDisc N d₀ Q₀ s = (q - p) ^ 2 := by
  refine ⟨?_, ?_⟩
  · unfold secondSquareDisc
    have h1 : (s + ε) ^ 2 + 4 * (d₀ * s - r₀) =
        (s + d₀ + (d₀ + ε)) ^ 2 - 4 * (d₀ * (d₀ + ε) + r₀) := by ring
    rw [← hEps, ← hN] at h1; exact h1
  · unfold secondSquareDisc
    have h2 : (((p + q) - (d₀ + Q₀)) + d₀ + Q₀) ^ 2 - 4 * (p * q) = (q - p) ^ 2 := by ring
    rw [← hs, hProd] at h2; exact h2

/-- Incremental TDM slot jump law and constant second difference `= 2` for `secondSquareDisc`. -/
theorem second_square_tdm_jump_and_const_accel (N d₀ Q₀ s ds : ℤ) :
    secondSquareDisc N d₀ Q₀ (s + ds) - secondSquareDisc N d₀ Q₀ s =
      ds * (2 * (s + d₀ + Q₀) + ds) ∧
    secondSquareDisc N d₀ Q₀ (s + 2) - 2 * secondSquareDisc N d₀ Q₀ (s + 1) +
      secondSquareDisc N d₀ Q₀ s = 2 := by
  unfold secondSquareDisc; exact ⟨by ring, by ring⟩

/-- Zero-branch proper divisor strike: `d ∣ N ∧ d < N`. -/
def ProperStrike (d N : ℕ) : Prop := d ∣ N ∧ d < N

/-- Exact `#009` `qrEncode` translation of zero-branch `ProperStrike`. -/
theorem properStrike_iff_qrEncode (d N : ℕ) (hd : 0 < d) :
    ProperStrike d N ↔ 2 ≤ (qrEncode N d).1 ∧ (qrEncode N d).2 = 0 := by
  unfold ProperStrike qrEncode
  constructor
  · rintro ⟨hdiv, hlt⟩
    have hr : N % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hdecomp : d * (N / d) + N % d = N := Nat.div_add_mod N d
    rw [hr, add_zero] at hdecomp
    have hq : 2 ≤ N / d := by
      by_contra hh
      have hle : N / d ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hh)
      have hmul : d * (N / d) ≤ d * 1 := Nat.mul_le_mul_left d hle
      rw [mul_one] at hmul
      linarith
    exact ⟨hq, hr⟩
  · rintro ⟨hq, hr⟩
    dsimp only at hq hr
    have hdiv : d ∣ N := Nat.dvd_of_mod_eq_zero hr
    have hdecomp : d * (N / d) + N % d = N := Nat.div_add_mod N d
    rw [hr, add_zero] at hdecomp
    have hmul : d * 2 ≤ d * (N / d) := Nat.mul_le_mul_left d hq
    exact ⟨hdiv, by linarith⟩

/-- Euclidean `√N` quotient reciprocity on the lower side `d * d ≤ N`, valid for all remainders. -/
theorem sqrt_quotient_reciprocity (N d : ℕ) (hd : 0 < d) (hsq : d * d ≤ N) :
    N / (N / d) = d ∧ N % (N / d) = N % d := by
  set q := N / d
  have hle : d ≤ q := (Nat.le_div_iff_mul_le hd).mpr hsq
  have hq : 0 < q := lt_of_lt_of_le hd hle
  have h_rem_lt : N % d < q := lt_of_lt_of_le (Nat.mod_lt N hd) hle
  have h_dm : d * q + N % d = N := Nat.div_add_mod N d
  have h_decomp : N = N % d + q * d := by
    calc N = d * q + N % d := h_dm.symm
      _ = N % d + q * d := by ring
  have h_div : N / q = d := by
    conv_lhs => rw [h_decomp]
    rw [Nat.add_mul_div_left (N % d) d hq, Nat.div_eq_of_lt h_rem_lt, zero_add]
  have h_mod : N % q = N % d := by
    conv_lhs => rw [h_decomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_rem_lt]
  exact ⟨h_div, h_mod⟩

/-- Reflection of `#009` `qrEncode` across the `√N` reciprocity line (`d * d ≤ N`), plus `qrDecode` roundtrip. -/
theorem qrEncode_sqrt_reflection (N d : ℕ) (hd : 0 < d) (hsq : d * d ≤ N) :
    qrEncode N (N / d) = (d, N % d) ∧ qrDecode d (qrEncode N d) = N := by
  rcases sqrt_quotient_reciprocity N d hd hsq with ⟨hdiv, hmod⟩
  exact ⟨by unfold qrEncode; rw [hdiv, hmod], qrDecode_qrEncode N d⟩

-- ============================================================================
-- SECTION 2: MODE 03 RAMANUJAN FOLD, PARSEVAL, QR INVERSION & G2.65 WELD
-- ============================================================================

/-- General `q ≥ 1` Mode 03 Zero-Sum Activation Folding Law:
    whenever `∑ c ∈ range q, anchor c = 0`, the `q`-lane dot product folds to `q - 1`
    multiplications `∑ c ∈ range (q - 1), (X c - X (q - 1)) * anchor c`. -/
theorem mode03_zero_sum_fold
    {q : ℕ} (hq : 1 ≤ q) (X anchor : ℕ → ℤ)
    (hZeroSum : ∑ c ∈ Finset.range q, anchor c = 0) :
    ∑ c ∈ Finset.range q, X c * anchor c =
      ∑ c ∈ Finset.range (q - 1), (X c - X (q - 1)) * anchor c := by
  set m := q - 1
  have hq_eq : q = m + 1 := (Nat.sub_add_cancel hq).symm
  rw [hq_eq, Finset.sum_range_succ] at hZeroSum ⊢
  have hm : anchor m = - ∑ c ∈ Finset.range m, anchor c := by linarith
  rw [hm]
  have hsub : ∀ c ∈ Finset.range m,
      (X c - X m) * anchor c = X c * anchor c - X m * anchor c := fun c _ => by ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Mode 03 Ramanujan `W_6` 6-lane zero-sum activation fold (`6` lanes → `5` multiplications). -/
theorem mode03_ramanujan_w6_zero_sum_fold
    (X0 X1 X2 X3 X4 X5 a0 a1 a2 a3 a4 a5 : ℤ)
    (hZeroSum : a0 + a1 + a2 + a3 + a4 + a5 = 0) :
    X0 * a0 + X1 * a1 + X2 * a2 + X3 * a3 + X4 * a4 + X5 * a5 =
      (X0 - X5) * a0 + (X1 - X5) * a1 + (X2 - X5) * a2 +
      (X3 - X5) * a3 + (X4 - X5) * a4 := by
  have ha5 : a5 = -(a0 + a1 + a2 + a3 + a4) := by linarith
  rw [ha5]
  ring

/-- General `Finset` DC-Bias Cancellation Law for Mode 03 (`∀ q : ℕ`):
    any zero-sum anchor annihilates an arbitrary constant activation shift `x_bias`. -/
theorem mode03_zero_sum_dc_bias_invariance
    (q : ℕ) (X anchor : ℕ → ℤ) (x_bias : ℤ)
    (hZeroSum : ∑ c ∈ Finset.range q, anchor c = 0) :
    (∑ c ∈ Finset.range q, (X c + x_bias) * anchor c) =
      ∑ c ∈ Finset.range q, X c * anchor c := by
  have hPoint : ∀ c ∈ Finset.range q,
      (X c + x_bias) * anchor c = X c * anchor c + x_bias * anchor c := fun c _ => by ring
  rw [Finset.sum_congr rfl hPoint, Finset.sum_add_distrib, ← Finset.mul_sum, hZeroSum, mul_zero, add_zero]

/-- Factored `W420` (`4 * 3 * 5 * 7 = 420`) Kronecker-Ramanujan 15-multiplication fold certificate:
    simultaneously preserves DC-bias invariance across all 4 CRT channels and folds each channel
    onto `3 + 2 + 4 + 6 = 15` multiplications. -/
theorem w420_kronecker_ramanujan_15_mul_fold
    (X4 a4 X3 a3 X5 a5 X7 a7 : ℕ → ℤ) (x_bias : ℤ)
    (h4 : ∑ c ∈ Finset.range 4, a4 c = 0)
    (h3 : ∑ c ∈ Finset.range 3, a3 c = 0)
    (h5 : ∑ c ∈ Finset.range 5, a5 c = 0)
    (h7 : ∑ c ∈ Finset.range 7, a7 c = 0) :
    (4 * 3 * 5 * 7 = (420 : ℕ)) ∧
    ((4 - 1) + (3 - 1) + (5 - 1) + (7 - 1) = (15 : ℕ)) ∧
    ((∑ c ∈ Finset.range 4, (X4 c + x_bias) * a4 c) +
     (∑ c ∈ Finset.range 3, (X3 c + x_bias) * a3 c) +
     (∑ c ∈ Finset.range 5, (X5 c + x_bias) * a5 c) +
     (∑ c ∈ Finset.range 7, (X7 c + x_bias) * a7 c) =
     (∑ c ∈ Finset.range 3, (X4 c - X4 3) * a4 c) +
     (∑ c ∈ Finset.range 2, (X3 c - X3 2) * a3 c) +
     (∑ c ∈ Finset.range 4, (X5 c - X5 4) * a5 c) +
     (∑ c ∈ Finset.range 6, (X7 c - X7 6) * a7 c)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [mode03_zero_sum_dc_bias_invariance 4 X4 a4 x_bias h4,
      mode03_zero_sum_dc_bias_invariance 3 X3 a3 x_bias h3,
      mode03_zero_sum_dc_bias_invariance 5 X5 a5 x_bias h5,
      mode03_zero_sum_dc_bias_invariance 7 X7 a7 x_bias h7,
      mode03_zero_sum_fold (by norm_num) X4 a4 h4,
      mode03_zero_sum_fold (by norm_num) X3 a3 h3,
      mode03_zero_sum_fold (by norm_num) X5 a5 h5,
      mode03_zero_sum_fold (by norm_num) X7 a7 h7]

/-- Division-free scaled Ramanujan Hyperplane Projection over `ℤ`:
    `ramanujanScaledHyperplaneProj q f r = q * f r - ∑ j ∈ range q, f j`. -/
def ramanujanScaledHyperplaneProj (q : ℕ) (f : ℕ → ℤ) (r : ℕ) : ℤ :=
  (q : ℤ) * f r - ∑ j ∈ Finset.range q, f j

/-- Zero-sum conservation across `Finset.range q` for `ramanujanScaledHyperplaneProj`. -/
theorem ramanujanScaledHyperplaneProj_sum_eq_zero (q : ℕ) (f : ℕ → ℤ) :
    (∑ r ∈ Finset.range q, ramanujanScaledHyperplaneProj q f r) = 0 := by
  unfold ramanujanScaledHyperplaneProj
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- General `wOrth` (`#053`) projection equivalence for `0 < q`:
    `∑ j ∈ range q, wOrth q r j * f j = ramanujanScaledHyperplaneProj q f (r % q)`. -/
theorem sum_wOrth_mul_eq_ramanujanScaledHyperplaneProj
    {q : ℕ} (hq : 0 < q) (f : ℕ → ℤ) (r : ℕ) :
    ∑ j ∈ Finset.range q, wOrth q r j * f j =
      ramanujanScaledHyperplaneProj q f (r % q) := by
  set r0 := r % q
  have hr0 : r0 ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt r hq)
  have hterm : ∀ j ∈ Finset.range q,
      wOrth q r j * f j = (if j = r0 then (q : ℤ) * f j else 0) - f j := by
    intro j hj
    have hjq : j < q := Finset.mem_range.mp hj
    unfold wOrth
    rw [Nat.mod_eq_of_lt hjq]
    by_cases heq : j = r0
    · have hmatch : r % q = j := heq.symm
      simp only [hmatch, heq, ↓reduceIte]
      ring
    · have hne : r % q ≠ j := fun h => heq h.symm
      simp only [hne, heq, ↓reduceIte]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [hr0, ↓reduceIte]
  rfl

/-- Exact `#053` `wOrth` weld for `r < q`:
    `ramanujanScaledHyperplaneProj q f r = ∑ j ∈ range q, wOrth q r j * f j`. -/
theorem ramanujanScaledHyperplaneProj_eq_sum_wOrth
    (q : ℕ) (f : ℕ → ℤ) (r : ℕ) (hr : r < q) :
    ramanujanScaledHyperplaneProj q f r = ∑ j ∈ Finset.range q, wOrth q r j * f j := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le r) hr
  rw [sum_wOrth_mul_eq_ramanujanScaledHyperplaneProj hq f r, Nat.mod_eq_of_lt hr]

/-- Exact `#125` `wOrthZ` weld at `r = 0` (`wOrthZ q j = q * [q ∣ j] - 1`):
    `ramanujanScaledHyperplaneProj q f 0 = ∑ j ∈ range q, wOrthZ q j * f j`. -/
theorem ramanujanScaledHyperplaneProj_zero_eq_sum_wOrthZ
    {q : ℕ} (hq : 0 < q) (f : ℕ → ℤ) :
    ramanujanScaledHyperplaneProj q f 0 = ∑ j ∈ Finset.range q, wOrthZ q j * f j := by
  rw [ramanujanScaledHyperplaneProj_eq_sum_wOrth q f 0 hq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsym : wOrth q 0 j = wOrth q j 0 := by
    unfold wOrth
    by_cases h : 0 % q = j % q
    · have h' : j % q = 0 % q := h.symm
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    · have h' : j % q ≠ 0 % q := Ne.symm h
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  exact congrArg (· * f j) hsym

/-- Integer Parseval-Plancherel Conservation Law (`q^2 ∑ f^2 - q M^2`) and `#053`
    parabolic tail energy identity. -/
theorem ramanujan_integer_parseval_conservation (q : ℕ) (f : ℕ → ℤ) :
    let M := ∑ r ∈ Finset.range q, f r
    ∑ r0 ∈ Finset.range q, (ramanujanScaledHyperplaneProj q f r0) ^ 2 =
      (q : ℤ) ^ 2 * (∑ r0 ∈ Finset.range q, (f r0) ^ 2) - (q : ℤ) * M ^ 2 := by
  dsimp only
  set M := ∑ r ∈ Finset.range q, f r
  have h_expand : ∀ r0, (ramanujanScaledHyperplaneProj q f r0) ^ 2 =
      ((q : ℤ) ^ 2 * (f r0) ^ 2 - (2 * (q : ℤ) * M) * f r0) + M ^ 2 := by
    intro r0
    unfold ramanujanScaledHyperplaneProj
    change ((q : ℤ) * f r0 - M) ^ 2 =
      ((q : ℤ) ^ 2 * (f r0) ^ 2 - (2 * (q : ℤ) * M) * f r0) + M ^ 2
    ring
  simp_rw [h_expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change ((q : ℤ) ^ 2 * ∑ x ∈ Finset.range q, f x ^ 2 - 2 * (q : ℤ) * M * M) +
    (q : ℤ) * M ^ 2 =
    (q : ℤ) ^ 2 * ∑ r0 ∈ Finset.range q, f r0 ^ 2 - (q : ℤ) * M ^ 2
  ring

/-- `#053` Window Parabolic Tail-Energy Weld:
    matches the boundary overhang energy `r_tail * (q - r_tail)^2 + (q - r_tail) * (-r_tail)^2`
    to `q * r_tail * (q - r_tail)` and `4 * E_tail + q * (q - 2 * r_tail)^2 = q^3`. -/
theorem localized_window_tail_parseval_and_parabola_weld (q Q_frames r_tail : ℤ) :
    r_tail * (q * (Q_frames + 1) - (q * Q_frames + r_tail)) ^ 2 +
      (q - r_tail) * (q * Q_frames - (q * Q_frames + r_tail)) ^ 2 =
        q * r_tail * (q - r_tail) ∧
    4 * (q * r_tail * (q - r_tail)) + q * (q - 2 * r_tail) ^ 2 = q ^ 3 :=
  ⟨by ring, localized_window_parseval_qr_tail_parabola q r_tail⟩

/-- Exact QR Inversion of `ramanujanScaledHyperplaneProj` (`0 < q`):
    every lane value `f r0` reconstructs bit-for-bit from its hyperplane projection and `(M / q, M % q)`
    with zero division remainder. -/
theorem ramanujan_proj_qr_exact_inversion {q : ℕ} (hq : 0 < q) (f : ℕ → ℤ) (r0 : ℕ) :
    let qZ : ℤ := (q : ℤ)
    let M := ∑ r ∈ Finset.range q, f r
    (M / qZ) + (ramanujanScaledHyperplaneProj q f r0 + (M % qZ)) / qZ = f r0 ∧
    (ramanujanScaledHyperplaneProj q f r0 + (M % qZ)) % qZ = 0 := by
  dsimp only
  set qZ : ℤ := (q : ℤ)
  set M := ∑ r ∈ Finset.range q, f r
  have hq_ne : qZ ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  have hM : qZ * (M / qZ) + M % qZ = M := Int.mul_ediv_add_emod M qZ
  have h_mul : ramanujanScaledHyperplaneProj q f r0 + M % qZ = qZ * (f r0 - M / qZ) := by
    unfold ramanujanScaledHyperplaneProj
    calc
      qZ * f r0 - M + M % qZ
          = qZ * f r0 - (qZ * (M / qZ) + M % qZ) + M % qZ := by rw [hM]
      _ = qZ * (f r0 - M / qZ) := by ring
  rw [h_mul]
  refine ⟨?_, Int.mul_emod_right qZ (f r0 - M / qZ)⟩
  rw [Int.mul_ediv_cancel_left _ hq_ne]
  ring

/-- Single-Carry Homomorphic Dot-Product Equivariance for Mode 03:
    across any superblock `I`, resolving the carry `R_tot / d` and `R_tot % d` once at the end
    reconstructs `∑ i ∈ I, x i * w i` exactly. -/
theorem mode03_homomorphic_dot_equivariance
    (I : Finset ℕ) (q : ℕ) (d : ℤ) (x w laneAnchor : ℕ → ℤ) :
    let L_tot := ∑ i ∈ I, x i * laneAnchor (i % q)
    let Q_tot := ∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) / d)
    let R_tot := ∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) % d)
    L_tot + d * (Q_tot + R_tot / d) + (R_tot % d) = ∑ i ∈ I, x i * w i := by
  dsimp only
  set L_tot := ∑ i ∈ I, x i * laneAnchor (i % q)
  set Q_tot := ∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) / d)
  set R_tot := ∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) % d)
  have h_ediv : d * (R_tot / d) + R_tot % d = R_tot := Int.mul_ediv_add_emod R_tot d
  have h_qr_sum : d * Q_tot + R_tot = ∑ i ∈ I, x i * (w i - laneAnchor (i % q)) := by
    dsimp only [Q_tot, R_tot]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := Int.mul_ediv_add_emod (w i - laneAnchor (i % q)) d
    calc
      d * (x i * ((w i - laneAnchor (i % q)) / d)) +
          x i * ((w i - laneAnchor (i % q)) % d)
        = x i * (d * ((w i - laneAnchor (i % q)) / d) +
            (w i - laneAnchor (i % q)) % d) := by ring
      _ = x i * (w i - laneAnchor (i % q)) := by rw [hi]
  have h_total : L_tot + ∑ i ∈ I, x i * (w i - laneAnchor (i % q)) = ∑ i ∈ I, x i * w i := by
    dsimp only [L_tot]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc
    L_tot + d * (Q_tot + R_tot / d) + R_tot % d
      = L_tot + (d * Q_tot + (d * (R_tot / d) + R_tot % d)) := by ring
    _ = L_tot + (d * Q_tot + R_tot) := by rw [h_ediv]
    _ = L_tot + ∑ i ∈ I, x i * (w i - laneAnchor (i % q)) := by rw [h_qr_sum]
    _ = ∑ i ∈ I, x i * w i := h_total

/-- `G2.65` `wheelResidZ` Single-Wave Bridge (`W_wheel = 1`, `T_wave = W`):
    `wheelResidZ f 1 W x` equals `ramanujanScaledHyperplaneProj W f x` identically, so
    `∑ x ∈ range W, wheelResidZ f 1 W x = 0` and any DC bias `x_bias` is annihilated. -/
theorem wheelResidZ_unit_wave_eq_ramanujan_and_dc_annihilate
    (W : ℕ) (f X : ℕ → ℤ) (x_bias : ℤ) :
    (∀ x : ℕ, wheelResidZ f 1 W x = ramanujanScaledHyperplaneProj W f x) ∧
    (∑ x ∈ Finset.range W, wheelResidZ f 1 W x = 0) ∧
    (∑ x ∈ Finset.range W, (X x + x_bias) * wheelResidZ f 1 W x =
      ∑ x ∈ Finset.range W, X x * wheelResidZ f 1 W x) := by
  have h_eq : ∀ x : ℕ, wheelResidZ f 1 W x = ramanujanScaledHyperplaneProj W f x := fun x => by
    unfold wheelResidZ wheelProjZ wheelClassSumZ ramanujanScaledHyperplaneProj
    rw [Nat.mod_one]
    simp only [mul_one, add_zero]
  have h_zero : ∑ x ∈ Finset.range W, wheelResidZ f 1 W x = 0 := by
    simp_rw [h_eq]
    exact ramanujanScaledHyperplaneProj_sum_eq_zero W f
  have h_dc : ∑ x ∈ Finset.range W, (X x + x_bias) * wheelResidZ f 1 W x =
      ∑ x ∈ Finset.range W, X x * wheelResidZ f 1 W x := by
    simp_rw [h_eq]
    exact mode03_zero_sum_dc_bias_invariance W X (ramanujanScaledHyperplaneProj W f) x_bias
      (ramanujanScaledHyperplaneProj_sum_eq_zero W f)
  exact ⟨h_eq, h_zero, h_dc⟩

/-- `G2.65` Full-Wave `wheelResidZ` Zero-Sum & DC-Bias Annihilation Bridge (`0 < W`, `∀ T`):
    `∑ x ∈ range (T * W), wheelResidZ f W T x = 0`, orthogonal to `wheelProjZ f W T` and any
    constant activation bias `x_bias`. -/
theorem wheelResidZ_full_wave_zero_sum_and_dc_annihilate
    (f X : ℕ → ℤ) (W T : ℕ) (hW : 0 < W) (x_bias : ℤ) :
    (∑ x ∈ Finset.range (T * W), wheelResidZ f W T x = 0) ∧
    (∑ x ∈ Finset.range (T * W), wheelProjZ f W T x * wheelResidZ f W T x = 0) ∧
    (∑ x ∈ Finset.range (T * W), (X x + x_bias) * wheelResidZ f W T x =
      ∑ x ∈ Finset.range (T * W), X x * wheelResidZ f W T x) := by
  have h_sum : ∑ x ∈ Finset.range (T * W), wheelResidZ f W T x = 0 := by
    have h := wheelResidZ_orthogonal_periodic f (fun _ => (1 : ℤ)) W T hW (fun _ _ _ => rfl)
    simpa only [one_mul] using h
  have h_orth := wheelProjZ_orthogonal_wheelResidZ f W T hW
  have h_dc : ∑ x ∈ Finset.range (T * W), (X x + x_bias) * wheelResidZ f W T x =
      ∑ x ∈ Finset.range (T * W), X x * wheelResidZ f W T x := by
    have hpt : ∀ x ∈ Finset.range (T * W),
        (X x + x_bias) * wheelResidZ f W T x =
          X x * wheelResidZ f W T x + x_bias * wheelResidZ f W T x := fun x _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, h_sum, mul_zero, add_zero]
  exact ⟨h_sum, h_orth, h_dc⟩

-- ============================================================================
-- SECTION 3: O(1) LOCAL SHIFT WITNESS & SHARED-CORE GENERATOR RESURRECTION
-- ============================================================================

/-- Modular obstruction modulo `q`: `x % q = 0 ∨ x % q = E % q`. -/
def IsModularObstructed (E q x : ℕ) : Prop := x % q = 0 ∨ x % q = E % q

/-- Physical OMC sieve obstruction: retains prime generators `x = q` and `E - x = q`. -/
def IsPhysicalObstructed (E q x : ℕ) : Prop := (q < x ∧ x % q = 0) ∨ (q < E - x ∧ (E - x) % q = 0)

/-- Survivor of the paired modular obstruction modulo `q`. -/
def IsModularSurvivor (E q x : ℕ) : Prop := x % q ≠ 0 ∧ x % q ≠ E % q

/-- Canonical `O(1)` local shift witness for any odd prime modulus `q ≥ 3`. -/
def localShiftWitness (E q : ℕ) : ℕ := if E % q = 1 then 2 else 1

/-- Unconditional survival of `localShiftWitness E q` for every modulus `q ≥ 3`. -/
theorem localShiftWitness_survives (E q : ℕ) (hq : 3 ≤ q) :
    1 ≤ localShiftWitness E q ∧
    localShiftWitness E q < q ∧
    IsModularSurvivor E q (localShiftWitness E q) := by
  unfold localShiftWitness IsModularSurvivor
  have h1_lt : 1 < q := by linarith
  have h2_lt : 2 < q := by linarith
  have h1_mod : 1 % q = 1 := Nat.mod_eq_of_lt h1_lt
  have h2_mod : 2 % q = 2 := Nat.mod_eq_of_lt h2_lt
  split_ifs with hE
  · refine ⟨by norm_num, h2_lt, ?_, ?_⟩
    · rw [h2_mod]; norm_num
    · rw [h2_mod, hE]; norm_num
  · refine ⟨by norm_num, h1_lt, ?_, ?_⟩
    · rw [h1_mod]; norm_num
    · rw [h1_mod]; exact Ne.symm hE

/-- Exact Shared-Core Generator Resurrection Theorem:
    for `2 * q < E`, the generator endpoint `x = q` escapes physical OMC obstruction
    `¬ IsPhysicalObstructed E q q` iff `(E - q) % q ≠ 0` (equivalently `(qrEncode (E - q) q).2 ≠ 0`). -/
theorem generator_endpoint_survives_physical_iff_not_shared_core
    (E q : ℕ) (hE : 2 * q < E) :
    ¬ IsPhysicalObstructed E q q ↔ (E - q) % q ≠ 0 := by
  unfold IsPhysicalObstructed
  have hNotLt : ¬ (q < q) := Nat.lt_irrefl q
  have hMirrorLt : q < E - q := Nat.lt_sub_of_add_lt (by linarith)
  constructor
  · intro hNot hMod
    exact hNot (Or.inr ⟨hMirrorLt, hMod⟩)
  · intro hNe hObs
    rcases hObs with ⟨hLt, _⟩ | ⟨_, hMod⟩
    · exact hNotLt hLt
    · exact hNe hMod

/-- Quotient-One (`Q = 1`) Zero-Free Dead-Zone Theorem:
    for any `q < x < 2 * q`, `x / q = 1` and `x % q = x - q > 0`, so `q` never divides `x`. -/
theorem quotient_one_dead_zone
    (q x : ℕ) (hqLower : q < x) (hqUpper : x < 2 * q) :
    0 < x - q ∧ x - q < q ∧ x / q = 1 ∧ x % q = x - q ∧ x % q ≠ 0 := by
  have hPos : 0 < x - q := Nat.sub_pos_of_lt hqLower
  have hLt : x - q < q := Nat.sub_lt_left_of_lt_add hqLower.le (by linarith)
  have hxq_mod : (x - q) + q = x := Nat.sub_add_cancel hqLower.le
  have hxq_add : (x - q) + 1 * q = x := by rw [one_mul, hxq_mod]
  have hqPos : 0 < q := lt_trans hPos hLt
  have hDiv : x / q = 1 := by
    conv_lhs => rw [← hxq_add]
    rw [Nat.add_mul_div_right (x - q) 1 hqPos, Nat.div_eq_of_lt hLt, zero_add]
  have hMod : x % q = x - q := by
    conv_lhs => rw [← hxq_mod]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hLt]
  have hNe : x % q ≠ 0 := by
    rw [hMod]
    exact hPos.ne'
  exact ⟨hPos, hLt, hDiv, hMod, hNe⟩

/-- `G4` Exact Reciprocal Carry Mirror Law:
    when `E = d * K` and `x = d * Qx + rx` with `0 < rx < d`, the complement `E - x` splits as
    `d * (K - Qx - 1) + (d - rx)` with `0 < d - rx < d` and exact carry `1`. -/
theorem g4_reciprocal_carry_mirror_law
    (E d K x Qx rx : ℤ)
    (hE : E = d * K)
    (hx : x = d * Qx + rx)
    (hrPos : 0 < rx)
    (hrLt : rx < d) :
    E - x = d * (K - Qx - 1) + (d - rx) ∧
    0 < d - rx ∧
    d - rx < d ∧
    Qx + (K - Qx - 1) + 1 = K := by
  refine ⟨?_, by linarith, by linarith, by ring⟩
  rw [hE, hx]
  ring

-- ============================================================================
-- SECTION 4: NATIVE OMEGA v4.0 ROTOR & χ_4 BURAU SQUARE SIGN SYNTHESIS
-- ============================================================================

private theorem odd_mod_four_cases {p : ℕ} (hodd : p % 2 = 1) : p % 4 = 1 ∨ p % 4 = 3 := by
  have hdm := Nat.div_add_mod p 4
  have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
  set r := p % 4
  rcases r with _ | _ | _ | _ | r'
  · exfalso
    have h2 : p % 2 = 0 := by
      rw [show p = 2 * (2 * (p / 4)) by linarith, Nat.mul_mod_right]
    linarith
  · exact Or.inl rfl
  · exfalso
    have h2 : p % 2 = 0 := by
      rw [show p = 2 * (2 * (p / 4) + 1) by linarith, Nat.mul_mod_right]
    linarith
  · exact Or.inr rfl
  · linarith

private lemma chi4BurauParam_eq_one_of_mod4_one {p : ℕ} (h1 : p % 4 = 1) :
    chi4BurauParam p = ⟨1, 0⟩ := by
  unfold chi4BurauParam
  rw [h1]
  simp only [↓reduceIte]

private lemma chi4BurauParam_eq_gaussI_of_mod4_three {p : ℕ} (h3 : p % 4 = 3) :
    chi4BurauParam p = gaussI := by
  unfold chi4BurauParam gaussI
  rw [h3]
  simp only [OfNat.ofNat_ne_one, ↓reduceIte]

/-- Exact synthesis of `#136` `unitCircleRotor`, `#146` `omegaQuarterTurnRotor`, and
    `triadicIndexedRotor` on `bigOmega5UP n` (`1 ≤ n`), together with unit norm and period-4 lock. -/
theorem native_omega_v4_rotor_triadic_synthesis {n : ℕ} (hn : 1 ≤ n) :
    let I := indexedRSC5Of n
    unitCircleRotor (bigOmega5UP n) = omegaQuarterTurnRotor (bigOmega5UP n) ∧
    omegaQuarterTurnRotor (bigOmega5UP n) = triadicIndexedRotor I.k I.B I.ell ∧
    gaussNormSq (unitCircleRotor (bigOmega5UP n)) = 1 ∧
    unitCircleRotor (bigOmega5UP n + 4) = unitCircleRotor (bigOmega5UP n) := by
  exact ⟨rfl, omegaQuarterTurnRotor_eq_triadicIndexedRotor hn,
    unitCircleRotor_normSq_eq_one _, unitCircleRotor_period_four _⟩

/-- `#147` Cube-Frontier Exact Prime Indicator unified onto `#136` `unitCircleRotor` and `#146`
    `omegaQuarterTurnRotor`. -/
theorem screened_cube_frontier_prime_iff_unitCircleRotor_im_one
    {n : ℕ} (hn2 : 2 ≤ n) (hle2 : bigOmega5UP n ≤ 2) :
    (Nat.Prime n ↔ (unitCircleRotor (bigOmega5UP n)).im = 1) ∧
    (Nat.Prime n ↔ (omegaQuarterTurnRotor (bigOmega5UP n)).im = 1) :=
  ⟨screened_cube_frontier_prime_iff_rotor_im_one hn2 hle2,
   screened_cube_frontier_prime_iff_rotor_im_one hn2 hle2⟩

/-- `#133` `chi4BurauParam` Rotor & Square-Sign Alignment:
    - `chi4BurauParam p ^ 2 = ⟨chi4Int (p : ℤ), 0⟩` and `gaussNormSq (chi4BurauParam p) = 1`,
    - Split class (`p % 4 = 1`) aligns with `unitCircleRotor 0` (`+1`, square `+1`),
    - Inert class (`p % 4 = 3`) aligns with `unitCircleRotor 1` (`+i`, square `unitCircleRotor 2 = -1`). -/
theorem chi4BurauParam_rotor_and_square_sign_alignment {p : ℕ} (hodd : p % 2 = 1) :
    chi4BurauParam p ^ 2 = ⟨chi4Int (p : ℤ), 0⟩ ∧
    gaussNormSq (chi4BurauParam p) = 1 ∧
    (p % 4 = 1 →
      chi4BurauParam p = unitCircleRotor 0 ∧
      chi4BurauParam p ^ 2 = unitCircleRotor 0 ∧
      chi4Int (p : ℤ) = 1) ∧
    (p % 4 = 3 →
      chi4BurauParam p = unitCircleRotor 1 ∧
      chi4BurauParam p ^ 2 = unitCircleRotor 2 ∧
      chi4Int (p : ℤ) = -1) := by
  have hsq := chi4BurauParam_sq_eq_chi4 hodd
  have hnorm : gaussNormSq (chi4BurauParam p) = 1 := by
    rcases odd_mod_four_cases hodd with h1 | h3
    · rw [chi4BurauParam_eq_one_of_mod4_one h1]
      unfold gaussNormSq
      norm_num
    · rw [chi4BurauParam_eq_gaussI_of_mod4_three h3]
      unfold gaussNormSq gaussI
      norm_num
  refine ⟨hsq, hnorm, ?_, ?_⟩
  · intro h1
    have hchi : chi4BurauParam p = unitCircleRotor 0 := by
      rw [chi4BurauParam_eq_one_of_mod4_one h1]
      unfold unitCircleRotor
      rw [pow_zero]
      rfl
    refine ⟨hchi, ?_, ?_⟩
    · rw [hchi]
      unfold unitCircleRotor
      rw [pow_zero, one_pow]
    · rw [chi4Int_natCast, hodd, h1]
      norm_num
  · intro h3
    have hchi : chi4BurauParam p = unitCircleRotor 1 := by
      rw [chi4BurauParam_eq_gaussI_of_mod4_three h3]
      unfold unitCircleRotor
      rw [pow_one]
    refine ⟨hchi, ?_, ?_⟩
    · rw [hchi]
      unfold unitCircleRotor
      rw [pow_one, pow_two]
    · rw [chi4Int_natCast, hodd, h3]
      norm_num

/-- Odd-Square Alignment between `#133` `chi4BurauParam`, `chi4Int`, and `#146`/`#147` `bigOmega5UP`:
    for every odd prime `p`, `(p * p) % 4 = 1` gives `chi4BurauParam (p * p) = unitCircleRotor 0`
    (`chi4Int (p^2) = +1`), while `omegaQuarterTurnRotor (bigOmega5UP (p * p)) = unitCircleRotor 2`
    (`(-1, 0)`, whose square is `(+1, 0)`). -/
theorem chi4BurauParam_prime_square_alignment {p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    (p * p) % 4 = 1 ∧
    chi4BurauParam (p * p) = unitCircleRotor 0 ∧
    chi4BurauParam (p * p) ^ 2 = ⟨1, 0⟩ ∧
    chi4Int ((p * p : ℕ) : ℤ) = 1 ∧
    omegaQuarterTurnRotor (bigOmega5UP (p * p)) = unitCircleRotor 2 ∧
    omegaQuarterTurnRotor (bigOmega5UP (p * p)) ^ 2 = ⟨1, 0⟩ := by
  have hpp4 : (p * p) % 4 = 1 := by
    rw [Nat.mul_mod]
    rcases odd_mod_four_cases hodd with h1 | h3
    · rw [h1]
    · rw [h3]
  have hpp2 : (p * p) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
  have hchi : chi4BurauParam (p * p) = unitCircleRotor 0 := by
    rw [chi4BurauParam_eq_one_of_mod4_one hpp4]
    exact (pow_zero gaussI).symm
  have hchi_sq : chi4BurauParam (p * p) ^ 2 = ⟨1, 0⟩ := by
    rw [hchi]
    calc
      (unitCircleRotor 0) ^ 2 = (gaussI ^ 0) ^ 2 := rfl
      _ = (1 : GaussInt) ^ 2 := by rw [pow_zero]
      _ = 1 := one_pow 2
      _ = ⟨1, 0⟩ := rfl
  have hchi_int : chi4Int ((p * p : ℕ) : ℤ) = 1 := by
    rw [chi4Int_natCast, hpp2, hpp4]
    norm_num
  have hrot : omegaQuarterTurnRotor (bigOmega5UP (p * p)) = unitCircleRotor 2 := by
    rw [(rotor_p2_and_sqa_eq_neg_one_real_vs_depth4 hp hp).2.2.1]
    calc
      ({ re := (-1 : ℤ), im := 0 } : GaussInt) = -1 := rfl
      _ = gaussI * gaussI := gaussI_sq.symm
      _ = gaussI ^ 2 := (pow_two gaussI).symm
  have hrot_sq : omegaQuarterTurnRotor (bigOmega5UP (p * p)) ^ 2 = ⟨1, 0⟩ := by
    rw [hrot]
    calc
      (unitCircleRotor 2) ^ 2 = (gaussI ^ 2) ^ 2 := rfl
      _ = gaussI ^ (2 * 2) := (pow_mul gaussI 2 2).symm
      _ = 1 := gaussI_pow_four
      _ = ⟨1, 0⟩ := rfl
  exact ⟨hpp4, hchi, hchi_sq, hchi_int, hrot, hrot_sq⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine
