module

public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import Operations.OMC.NativeOmegaV4_OSPBridge
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
public import RiemannHypothesis.Research.LiArchimedeanLaguerreWeld

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators NNReal ENNReal
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanPointwiseSplit
open ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanLaguerreWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH6.1`): QUARTER-TURN BILATERAL EULER PRODUCT, EVEN-CHANNEL
--            CANCELLATION & CRITICAL-STRIP `Re(s) > 1/3` MONOMIAL REMAINDER
-- ============================================================================

/-- Complex quarter-turn character `(i^j)^{bigOmega5UP n}` for `j ∈ {0, 1, 2, 3}`:
    `j = 0 ↦ 1`, `j = 1 ↦ R(n) = i^{Ω(n)}`, `j = 2 ↦ R(n)^2 = (-1)^{Ω(n)}` (Liouville),
    `j = 3 ↦ conj(R(n)) = (-i)^{Ω(n)}`. -/
noncomputable def quarterTurnPhaseWeight (j n : ℕ) : ℂ :=
  (Complex.I ^ j) ^ (bigOmega5UP n)

/-- Exact `Ω(n) ≡ r (mod 4)` channel filter isolating linear primes (`r = 1`),
    prime squares (`r = 2`), prime cubes (`r = 3`), and depth-4 `SQ/SQ` (`r = 0`). -/
noncomputable def quarterTurnChannelFilter (r : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  if bigOmega5UP n % 4 = r % 4 then w n else 0

/-- Prime-supported critical-strip remainder term `T_p(s)` of
    `-G_i'/G_i(s, w) - i(-L'/L(s, w)) + (1 + i)(-L'/L(2s, w^2))`,
    collapsing algebraically to the single cubic monomial `-2i z_p^3 / ((1 - i z_p)(1 - z_p^2))`. -/
noncomputable def quarterTurnCriticalStripRemainderTerm (w : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  if Nat.Prime n then
    let zp : ℂ := w n * ((n : ℂ) ^ (-s))
    ((Real.log (n : ℝ) : ℝ) : ℂ) * ((-2 * Complex.I * zp ^ 3) / ((1 - Complex.I * zp) * (1 - zp ^ 2)))
  else 0

/-- **`GRH6.1a` (Quarter-Turn Bilateral Euler Product, Even-Channel Log-Derivative &
    Exact Monomial Critical-Strip Collapse):**
    For every `zp : ℂ` with `‖zp‖ < 1` (e.g., `zp = χ(p) p^{-s}` on `Re(s) > 0`):
    1. All denominators `1 - i zp`, `1 + i zp`, `1 - zp`, `1 - zp^2`, `1 + zp^2`, `1 - zp^4` are nonzero;
    2. **Bilateral Conjugate Product (`G_i · G_{-i} = L(4s, χ^4) / L(2s, χ^2)`):**
       `(1 / (1 - i zp)) * (1 / (1 + i zp)) = (1 - zp^2) / (1 - zp^4)`
       (cancelling the imaginary exponent of `RH-GUARD-12` and restoring a pure meromorphic ratio!);
    3. **Even-Depth (`S^2 / S^4`, `Im R = 0`) Log-Derivative Identity:**
       `((i zp)/(1 - i zp) + (-i zp)/(1 + i zp)) / 2 = 2 * (zp^4/(1 - zp^4)) - zp^2/(1 - zp^2)`;
    4. **Exact Critical-Strip Monomial Collapse (`R_3`):**
       `(i zp)/(1 - i zp) - i * (zp/(1 - zp)) + (1 + i) * (zp^2/(1 - zp^2)) = (-2i zp^3) / ((1 - i zp)(1 - zp^2))`. -/
theorem quarterTurn_bilateral_euler_and_logDeriv_identities (zp : ℂ) (hz : ‖zp‖ < 1) :
    (1 - Complex.I * zp ≠ 0 ∧ 1 + Complex.I * zp ≠ 0 ∧ 1 - zp ≠ 0 ∧
     1 - zp ^ 2 ≠ 0 ∧ 1 + zp ^ 2 ≠ 0 ∧ 1 - zp ^ 4 ≠ 0) ∧
    (1 / (1 - Complex.I * zp)) * (1 / (1 + Complex.I * zp)) = (1 - zp ^ 2) / (1 - zp ^ 4) ∧
    ((Complex.I * zp) / (1 - Complex.I * zp) + (-Complex.I * zp) / (1 + Complex.I * zp)) / 2 =
      2 * (zp ^ 4 / (1 - zp ^ 4)) - zp ^ 2 / (1 - zp ^ 2) ∧
    (Complex.I * zp) / (1 - Complex.I * zp) - Complex.I * (zp / (1 - zp)) +
        (1 + Complex.I) * (zp ^ 2 / (1 - zp ^ 2)) =
      (-2 * Complex.I * zp ^ 3) / ((1 - Complex.I * zp) * (1 - zp ^ 2)) := by
  have hnn : 0 ≤ ‖zp‖ := norm_nonneg zp
  have h1m : 1 - Complex.I * zp ≠ 0 := (quarter_turn_euler_factor_identity zp hz).1
  have h1p : 1 + Complex.I * zp ≠ 0 := by
    intro h0
    have heq : Complex.I * zp = -1 := eq_neg_of_add_eq_zero_right h0
    have h1 : ‖Complex.I * zp‖ = 1 := by rw [heq, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_I, one_mul] at h1; linarith
  have h1z : 1 - zp ≠ 0 := by
    intro h0; have heq : zp = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hz; exact lt_irrefl 1 hz
  have h2m : 1 - zp ^ 2 ≠ 0 := by
    intro h0; have heq : zp ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    have h1 : ‖zp‖ ^ 2 = 1 := by rw [← norm_pow, heq, norm_one]
    nlinarith
  have h2p : 1 + zp ^ 2 ≠ 0 := by
    have h := (quarter_turn_euler_factor_identity zp hz).2.1
    simpa [sq] using h
  have h4m : 1 - zp ^ 4 ≠ 0 := by
    intro h0; have heq : zp ^ 4 = 1 := (sub_eq_zero.mp h0).symm
    have h1 : ‖zp‖ ^ 4 = 1 := by rw [← norm_pow, heq, norm_one]
    have hsq : ‖zp‖ ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (‖zp‖ ^ 2)]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hprod : (1 / (1 - Complex.I * zp)) * (1 / (1 + Complex.I * zp)) = (1 - zp ^ 2) / (1 - zp ^ 4) := by
    field_simp [h1m, h1p, h4m]
    ring_nf; simp only [hI2]; ring
  have heven : ((Complex.I * zp) / (1 - Complex.I * zp) + (-Complex.I * zp) / (1 + Complex.I * zp)) / 2 =
      2 * (zp ^ 4 / (1 - zp ^ 4)) - zp ^ 2 / (1 - zp ^ 2) := by
    field_simp [h1m, h1p, h2m, h4m]
    ring_nf; simp only [hI2]; ring
  have hR3 : (Complex.I * zp) / (1 - Complex.I * zp) - Complex.I * (zp / (1 - zp)) +
      (1 + Complex.I) * (zp ^ 2 / (1 - zp ^ 2)) =
      (-2 * Complex.I * zp ^ 3) / ((1 - Complex.I * zp) * (1 - zp ^ 2)) := by
    field_simp [h1m, h1z, h2m]
    ring_nf; simp only [hI2]; ring
  exact ⟨⟨h1m, h1p, h1z, h2m, h2p, h4m⟩, hprod, heven, hR3⟩

private theorem log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hε]
  linarith

/-- **`GRH6.1b` (Unconditional Absolute Convergence of the Critical-Strip Quarter-Turn Remainder
    `R_3(s, w)` on ALL of `Re(s) > 1/3`, Strictly Covering the Critical Line `Re(s) = 1/2`):**
    For every bounded weight `‖w n‖ ≤ 1` (covering both `ζ` and all Dirichlet `L(s, χ)`) and
    every `s : ℂ` with `1 / 3 < s.re`:
    1. `quarterTurnCriticalStripRemainderTerm w s` matches the exact log-derivative residual at every prime `p`;
    2. `Summable (fun n : ℕ => ‖quarterTurnCriticalStripRemainderTerm w s n‖)`. -/
theorem quarterTurn_criticalStrip_remainder_summable
    (w : ℕ → ℂ) (hw : ∀ n : ℕ, ‖w n‖ ≤ 1) {s : ℂ} (hs : (1 / 3 : ℝ) < s.re) :
    (∀ p : ℕ, Nat.Prime p →
      let zp : ℂ := w p * ((p : ℂ) ^ (-s))
      ‖zp‖ < 1 ∧
      quarterTurnCriticalStripRemainderTerm w s p =
        ((Real.log (p : ℝ) : ℝ) : ℂ) *
          ((Complex.I * zp) / (1 - Complex.I * zp) - Complex.I * (zp / (1 - zp)) +
            (1 + Complex.I) * (zp ^ 2 / (1 - zp ^ 2)))) ∧
    Summable (fun n : ℕ => ‖quarterTurnCriticalStripRemainderTerm w s n‖) := by
  set σ : ℝ := s.re
  have hσ_pos : 0 < σ := by linarith
  set r2 : ℝ := (2 : ℝ) ^ (-σ)
  have hr2_pos : 0 < r2 := Real.rpow_pos_of_pos two_pos (-σ)
  have hr2_lt1 : r2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hzp_bound : ∀ p : ℕ, Nat.Prime p →
      ‖w p * ((p : ℂ) ^ (-s))‖ ≤ (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) ≤ r2 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hnorm_p : ‖((p : ℂ) ^ (-s))‖ = (p : ℝ) ^ (-σ) := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-s)]
      simp [σ]
    have h1 : ‖w p * ((p : ℂ) ^ (-s))‖ ≤ (p : ℝ) ^ (-σ) := by
      rw [norm_mul, hnorm_p]
      calc ‖w p‖ * (p : ℝ) ^ (-σ) ≤ 1 * (p : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right (hw p) (Real.rpow_nonneg hp_pos.le _)
        _ = (p : ℝ) ^ (-σ) := one_mul _
    have h2 : (p : ℝ) ^ (-σ) ≤ r2 :=
      Real.rpow_le_rpow_of_nonpos two_pos hp2 (by linarith)
    exact ⟨h1, h2⟩
  have hpt : ∀ p : ℕ, Nat.Prime p →
      let zp : ℂ := w p * ((p : ℂ) ^ (-s))
      ‖zp‖ < 1 ∧
      quarterTurnCriticalStripRemainderTerm w s p =
        ((Real.log (p : ℝ) : ℝ) : ℂ) *
          ((Complex.I * zp) / (1 - Complex.I * zp) - Complex.I * (zp / (1 - zp)) +
            (1 + Complex.I) * (zp ^ 2 / (1 - zp ^ 2))) := by
    intro p hp; dsimp only
    have hlt : ‖w p * ((p : ℂ) ^ (-s))‖ < 1 :=
      lt_of_le_of_lt ((hzp_bound p hp).1.trans (hzp_bound p hp).2) hr2_lt1
    refine ⟨hlt, ?_⟩
    unfold quarterTurnCriticalStripRemainderTerm
    simp only [hp, ↓reduceIte]
    rw [(quarterTurn_bilateral_euler_and_logDeriv_identities _ hlt).2.2.2]
  set ε : ℝ := (3 * σ - 1) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  set d1 : ℝ := 1 - r2
  set d2 : ℝ := 1 - r2 ^ 2
  have hd1_pos : 0 < d1 := by dsimp only [d1]; linarith
  have hd2_pos : 0 < d2 := by dsimp only [d2]; nlinarith
  set C : ℝ := 2 / (d1 * d2 * ε)
  have hC_pos : 0 < C := by positivity
  have hsum_ref : Summable (fun n : ℕ => C * (((n : ℝ) ^ (1 + ε))⁻¹)) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε)).mul_left C
  refine ⟨hpt, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_ref⟩
  unfold quarterTurnCriticalStripRemainderTerm
  split_ifs with hp
  · set zp : ℂ := w n * ((n : ℂ) ^ (-s))
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hzb := hzp_bound n hp
    have hzn_le : ‖zp‖ ≤ r2 := hzb.1.trans hzb.2
    have hden1 : d1 ≤ ‖1 - Complex.I * zp‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (Complex.I * zp)
      rw [norm_one, norm_mul, Complex.norm_I, one_mul] at htri
      dsimp only [d1]; linarith
    have hden2 : d2 ≤ ‖1 - zp ^ 2‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (zp ^ 2)
      rw [norm_one, norm_pow] at htri
      have hsq : ‖zp‖ ^ 2 ≤ r2 ^ 2 := by nlinarith [norm_nonneg zp]
      dsimp only [d2]; linarith
    have hden_mul : d1 * d2 ≤ ‖(1 - Complex.I * zp) * (1 - zp ^ 2)‖ := by
      rw [norm_mul]; exact mul_le_mul hden1 hden2 hd2_pos.le (norm_nonneg _)
    have hnum_le : ‖-2 * Complex.I * zp ^ 3‖ ≤ 2 * (n : ℝ) ^ (-(3 * σ)) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow]
      have hpow3 : ‖zp‖ ^ 3 ≤ ((n : ℝ) ^ (-σ)) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hzb.1 3
      have hrp3 : ((n : ℝ) ^ (-σ)) ^ 3 = (n : ℝ) ^ (-(3 * σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
      rw [hrp3] at hpow3
      linarith
    have hfrac_le : ‖(-2 * Complex.I * zp ^ 3) / ((1 - Complex.I * zp) * (1 - zp ^ 2))‖ ≤
        (2 / (d1 * d2)) * (n : ℝ) ^ (-(3 * σ)) := by
      rw [norm_div]
      calc ‖-2 * Complex.I * zp ^ 3‖ / ‖(1 - Complex.I * zp) * (1 - zp ^ 2)‖
          ≤ (2 * (n : ℝ) ^ (-(3 * σ))) / (d1 * d2) :=
            div_le_div₀ (by positivity) hnum_le (mul_pos hd1_pos hd2_pos) hden_mul
        _ = (2 / (d1 * d2)) * (n : ℝ) ^ (-(3 * σ)) := by ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    have hlog_b := log_le_rpow_div hn_pos hε_pos
    have hexp_eq : (n : ℝ) ^ ε * (n : ℝ) ^ (-(3 * σ)) = ((n : ℝ) ^ (1 + ε))⁻¹ := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; dsimp only [ε]; ring
    calc Real.log (n : ℝ) * ‖(-2 * Complex.I * zp ^ 3) / ((1 - Complex.I * zp) * (1 - zp ^ 2))‖
        ≤ ((n : ℝ) ^ ε / ε) * ((2 / (d1 * d2)) * (n : ℝ) ^ (-(3 * σ))) :=
          mul_le_mul hlog_b hfrac_le (norm_nonneg _) (by positivity)
      _ = C * ((n : ℝ) ^ ε * (n : ℝ) ^ (-(3 * σ))) := by dsimp only [C]; ring
      _ = C * ((n : ℝ) ^ (1 + ε))⁻¹ := by rw [hexp_eq]
  · simp only [norm_zero]; positivity

-- ============================================================================
-- SECTION 2 (`GRH6.2`): EXACT `ℤ/4ℤ` QUARTER-TURN DFT CHANNEL SEPARATION
--            (`R`, `S^2`, `C^3`, `SQ/SQ`) & UNITARY ROTOR TOEPLITZ PSD
-- ============================================================================

private theorem complex_I_pow_mod4 (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  have hdm := Nat.div_add_mod k 4
  conv_lhs => rw [← hdm, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- **`GRH6.2` (Exact `ℤ/4ℤ` Quarter-Turn DFT Channel Indicator & Unitary Rotor Toeplitz PSD):**
    1. `quarterTurnPhaseWeight` has unit norm, recovers `#146`/`#148`'s `omegaQuarterTurnRotor` at `j = 1`,
       and recovers Astra's Liouville sign `R^2 = (-1)^{Ω(n)}` at `j = 2`;
    2. Exact 4-point `ℤ/4ℤ` DFT indicator isolating each `Ω(n) mod 4` channel (`R`, `S^2`, `C^3`, `SQ/SQ`);
    3. Exact 4-channel pointwise partition `∑ r < 4, quarterTurnChannelFilter r w n = w n`;
    4. Unconditional Hermitian PSD of `unitaryToeplitzForm N (gaussIntToComplex (omegaQuarterTurnRotor m)) c`
       for every depth `m : ℕ` (extending `GRH5.1b` to Native Omega v4.0's quarter-turn rotor!). -/
theorem z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd :
    (∀ j n : ℕ, ‖quarterTurnPhaseWeight j n‖ = 1) ∧
    (∀ n : ℕ, quarterTurnPhaseWeight 1 n = gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP n)) ∧
      quarterTurnPhaseWeight 2 n = (-1 : ℂ) ^ (bigOmega5UP n)) ∧
    (∀ r n : ℕ,
      (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4, (-Complex.I) ^ (j * r) * quarterTurnPhaseWeight j n =
        if bigOmega5UP n % 4 = r % 4 then 1 else 0) ∧
    (∀ (w : ℕ → ℂ) (n : ℕ), ∑ r ∈ Finset.range 4, quarterTurnChannelFilter r w n = w n) ∧
    (∀ (m N : ℕ) (c : ℕ → ℂ),
      unitaryToeplitzForm N (gaussIntToComplex (omegaQuarterTurnRotor m)) c =
        ((Complex.normSq (∑ j ∈ Finset.range N, c j * (Complex.I ^ m) ^ j) : ℝ) : ℂ) ∧
      (unitaryToeplitzForm N (gaussIntToComplex (omegaQuarterTurnRotor m)) c).im = 0 ∧
      0 ≤ (unitaryToeplitzForm N (gaussIntToComplex (omegaQuarterTurnRotor m)) c).re) := by
  have hnorm : ∀ j n : ℕ, ‖quarterTurnPhaseWeight j n‖ = 1 := fun j n => by
    unfold quarterTurnPhaseWeight; rw [norm_pow, norm_pow, Complex.norm_I, one_pow, one_pow]
  have h12 : ∀ n : ℕ, quarterTurnPhaseWeight 1 n = gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP n)) ∧
      quarterTurnPhaseWeight 2 n = (-1 : ℂ) ^ (bigOmega5UP n) := fun n => by
    unfold quarterTurnPhaseWeight
    rw [pow_one, Complex.I_sq, (gaussIntToComplex_omegaQuarterTurnRotor (bigOmega5UP n)).1]
    exact ⟨rfl, rfl⟩
  have hdft : ∀ r n : ℕ,
      (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4, (-Complex.I) ^ (j * r) * quarterTurnPhaseWeight j n =
        if bigOmega5UP n % 4 = r % 4 then 1 else 0 := by
    intro r n
    have hsum4 : ∀ f : ℕ → ℂ, ∑ j ∈ Finset.range 4, f j = f 0 + f 1 + f 2 + f 3 := fun f => by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hsum4]
    have hmod_step : ∀ j : ℕ, (-Complex.I) ^ (j * r) * quarterTurnPhaseWeight j n =
        ((-Complex.I) ^ (r % 4) * Complex.I ^ (bigOmega5UP n % 4)) ^ j := by
      intro j
      unfold quarterTurnPhaseWeight
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (r % 4) j, mul_comm (bigOmega5UP n % 4) j]
      have h1 : (-Complex.I) ^ (j * r) = (-Complex.I) ^ (j * (r % 4)) := by
        rw [mul_comm j r, mul_comm j (r % 4), pow_mul, pow_mul]
        have hm : (-Complex.I) ^ r = (-Complex.I) ^ (r % 4) := by
          have hdm := Nat.div_add_mod r 4
          conv_lhs => rw [← hdm, pow_add, pow_mul, neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num,
            Complex.I_pow_four, one_mul, one_pow, one_mul]
        rw [hm]
      have h2 : Complex.I ^ (j * bigOmega5UP n) = Complex.I ^ (j * (bigOmega5UP n % 4)) := by
        rw [mul_comm j (bigOmega5UP n), mul_comm j (bigOmega5UP n % 4), pow_mul, pow_mul,
          complex_I_pow_mod4 (bigOmega5UP n)]
      rw [h1, h2]
    simp_rw [hmod_step]
    have hmod_lt : ∀ k : ℕ, k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := fun k => by
      have hlt := Nat.mod_lt k (by norm_num : 0 < 4)
      rcases hm : k % 4 with _ | _ | _ | _ | m
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [hm] at hlt; linarith
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rcases hmod_lt (bigOmega5UP n) with hn | hn | hn | hn <;>
      rcases hmod_lt r with hr | hr | hr | hr <;>
      rw [hn, hr] <;> simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by norm_num, show (0 : ℕ) ≠ 2 by norm_num,
        show (0 : ℕ) ≠ 3 by norm_num, show (1 : ℕ) ≠ 0 by norm_num, show (1 : ℕ) ≠ 2 by norm_num,
        show (1 : ℕ) ≠ 3 by norm_num, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
        show (2 : ℕ) ≠ 3 by norm_num, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
        show (3 : ℕ) ≠ 2 by norm_num, pow_zero, pow_one] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hpart : ∀ (w : ℕ → ℂ) (n : ℕ), ∑ r ∈ Finset.range 4, quarterTurnChannelFilter r w n = w n := by
    intro w n
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quarterTurnChannelFilter]
    have hlt := Nat.mod_lt (bigOmega5UP n) (by norm_num : 0 < 4)
    rcases hm : bigOmega5UP n % 4 with _ | _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp
    · rw [hm] at hlt; linarith
  have htoep : ∀ (m N : ℕ) (c : ℕ → ℂ),
      unitaryToeplitzForm N (gaussIntToComplex (omegaQuarterTurnRotor m)) c =
        ((Complex.normSq (∑ j ∈ Finset.range N, c j * (Complex.I ^ m) ^ j) : ℝ) : ℂ) ∧
      (unitaryToeplitzForm N (gaussIntToComplex (omegaQuarterTurnRotor m)) c).im = 0 ∧
      0 ≤ (unitaryToeplitzForm N (gaussIntToComplex (omegaQuarterTurnRotor m)) c).re := by
    intro m N c
    have hg := gaussIntToComplex_omegaQuarterTurnRotor m
    have ht := (hilbert90_and_burau_unitary_toeplitz_psd N c).1 _ hg.2.1
    rw [hg.1] at ht ⊢
    exact ht
  exact ⟨hnorm, h12, hdft, hpart, htoep⟩

-- ============================================================================
-- SECTION 3 (`GRH6.3`): JESSE'S PRIMORIAL / FACTORIAL / SQUARORIAL ANCHOR
--            ZERO-LEAKAGE HIERARCHY (`30` vs `6! = 720` vs `30^2 = 900`)
-- ============================================================================

/-- Primorial anchor `P_3 = 2 * 3 * 5 = 30`. -/
def primorial30Anchor : ℕ := 30

/-- Squarorial anchor `P_3^2 = 30^2 = 900` (simultaneous zero leakage on `R` primes & `S^2` squares!). -/
def squarorial30Anchor : ℕ := 900

/-- **`GRH6.3` (Primorial vs. Factorial vs. Squarorial Zero-Leakage DFT Dichotomy):**
    Unifies `#147` (`localAnchorFreqExact_primorial_factorial_squarorial`) and
    `#148` (`bisected_anchor_dft_orthogonality`) across the three bisection anchors:
    1. **Primorial `30`:** zero DFT leakage on primes `{2, 3, 5}`, nonzero leakage on all squares `{4, 9, 25}`;
    2. **Factorial `6! = 720`:** zero DFT leakage on `{2, 3, 5, 4, 9}`, nonzero leakage on `25 = 5^2`;
    3. **Squarorial `30^2 = 900`:** zero DFT leakage simultaneously on ALL `{2, 3, 5, 4, 9, 25}`
       (orthogonally decoupling BOTH the linear prime `R` channels and prime-square `S^2` channels!). -/
theorem anchor_hierarchy_primorial_factorial_squarorial_zero_leakage :
    let dftSum : ℕ → ℕ → ℂ := fun A d =>
      Finset.sum (Finset.range A) (fun m => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ m)
    (dftSum primorial30Anchor 2 = 0 ∧ dftSum primorial30Anchor 3 = 0 ∧ dftSum primorial30Anchor 5 = 0 ∧
     ¬ (4 ∣ primorial30Anchor) ∧ ¬ (9 ∣ primorial30Anchor) ∧ ¬ (25 ∣ primorial30Anchor)) ∧
    (dftSum lighthouseFactorial6Anchor 2 = 0 ∧ dftSum lighthouseFactorial6Anchor 3 = 0 ∧
     dftSum lighthouseFactorial6Anchor 5 = 0 ∧ dftSum lighthouseFactorial6Anchor 4 = 0 ∧
     dftSum lighthouseFactorial6Anchor 9 = 0 ∧ ¬ (25 ∣ lighthouseFactorial6Anchor)) ∧
    (dftSum squarorial30Anchor 2 = 0 ∧ dftSum squarorial30Anchor 3 = 0 ∧
     dftSum squarorial30Anchor 5 = 0 ∧ dftSum squarorial30Anchor 4 = 0 ∧
     dftSum squarorial30Anchor 9 = 0 ∧ dftSum squarorial30Anchor 25 = 0) ∧
    (primorial30Anchor ≤ lighthouseFactorial6Anchor ∧ lighthouseFactorial6Anchor ≤ squarorial30Anchor) := by
  dsimp only
  have hzero : ∀ {A d : ℕ}, 2 ≤ d → d ∣ A →
      Finset.sum (Finset.range A) (fun m => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ m) = 0 :=
    fun hd2 hdvd => (bisected_anchor_dft_orthogonality hd2 hdvd).2.2
  refine ⟨⟨hzero (by norm_num) (by norm_num [primorial30Anchor]),
      hzero (by norm_num) (by norm_num [primorial30Anchor]),
      hzero (by norm_num) (by norm_num [primorial30Anchor]), by norm_num [primorial30Anchor],
      by norm_num [primorial30Anchor], by norm_num [primorial30Anchor]⟩,
    ⟨hzero (by norm_num) (by norm_num [lighthouseFactorial6Anchor]),
      hzero (by norm_num) (by norm_num [lighthouseFactorial6Anchor]),
      hzero (by norm_num) (by norm_num [lighthouseFactorial6Anchor]),
      hzero (by norm_num) (by norm_num [lighthouseFactorial6Anchor]),
      hzero (by norm_num) (by norm_num [lighthouseFactorial6Anchor]),
      by norm_num [lighthouseFactorial6Anchor]⟩,
    ⟨hzero (by norm_num) (by norm_num [squarorial30Anchor]),
      hzero (by norm_num) (by norm_num [squarorial30Anchor]),
      hzero (by norm_num) (by norm_num [squarorial30Anchor]),
      hzero (by norm_num) (by norm_num [squarorial30Anchor]),
      hzero (by norm_num) (by norm_num [squarorial30Anchor]),
      hzero (by norm_num) (by norm_num [squarorial30Anchor])⟩,
    ⟨by norm_num [primorial30Anchor, lighthouseFactorial6Anchor],
      by norm_num [lighthouseFactorial6Anchor, squarorial30Anchor]⟩⟩

-- ============================================================================
-- SECTION 4 (`GRH6.4` & `GRH6.5`): `ℤ/4ℤ` CHANNEL SPLIT & SQUARORIAL `900`
--            BISECTION ON `GRH5` WEIL SUMS AND `GRH2b` LAGUERRE-LI EQUIVALENCES
-- ============================================================================

/-- General `A`-anchor prefix `[0, A)` of the Guinand–Weil prime-power sum. -/
noncomputable def primePowerWeilPrefixAnchor (A : ℕ) (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range A, primePowerWeilTerm χZ g n

/-- General `A`-anchor wave tail `[A, ∞)` of the Guinand–Weil prime-power sum. -/
noncomputable def primePowerWeilWaveAnchor (A : ℕ) (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, primePowerWeilTerm χZ g (n + A)

/-- Forward (`ℂ`-linear in `χZ`) single-source Guinand–Weil prime-power term & sum. -/
noncomputable def primePowerWeilForwardTerm (χZ : ℕ → ℂ) (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  if isSingleSourceFlicker n then
    -((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (χZ n * g (Real.log (n : ℝ)))
  else 0

/-- Full forward (`ℂ`-linear in `χZ`) single-source Guinand–Weil prime-power sum. -/
noncomputable def primePowerWeilForwardSum (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, primePowerWeilForwardTerm χZ g n

/-- General `A`-anchor prefix `[0, A)` of the `n`-th regulated FTDM Laguerre coefficient. -/
noncomputable def primeLaguerrePrefixAnchor (A : ℕ) (w : ℕ → ℂ) (δ : ℝ) (n : ℕ) : ℂ :=
  ftdmPrefixSum A (regulatedFTDMLaguerreCoeff w δ n)

/-- General `A`-anchor wave tail `[A, ∞)` of the `n`-th regulated FTDM Laguerre coefficient. -/
noncomputable def primeLaguerreWaveAnchor (A : ℕ) (w : ℕ → ℂ) (δ : ℝ) (n : ℕ) : ℂ :=
  ftdmWaveTailSum A (regulatedFTDMLaguerreCoeff w δ n)

private theorem primePowerWeilForwardTerm_summable
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) :
    let g := shiftedGaussianConv S α t₀ x c
    Summable (fun n : ℕ => ‖primePowerWeilForwardTerm χZ g n‖) := by
  dsimp only
  set g := shiftedGaussianConv S α t₀ x c
  -- Compare against symmetric `primePowerWeilTerm` using constant twist `1` and `g`:
  -- Better: bound directly via `primePowerWeilSum_summable_and_6fact_bisection`? No, symmetric sum can cancel!
  -- Reuse the exact same Gaussian `exp(-α/4 * (log n)^2) ≤ exp(9/α) * n^{-3}` bound directly:
  set Cg : ℝ := ∑ j ∈ S, ∑ k ∈ S, ‖c j‖ * ‖c k‖ * Real.sqrt (Real.pi / (2 * α)) *
    Real.exp ((α / 2) * (x j - x k) ^ 2)
  have hCg_nn : 0 ≤ Cg := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hg_bound : ∀ y : ℝ, ‖g y‖ ≤ Cg * Real.exp (-(α / 4) * y ^ 2) := by
    intro y; unfold g shiftedGaussianConv
    refine (norm_sum_le S _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (norm_sum_le S _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    have hre_exp : (-(((α / 2 : ℝ) : ℂ) * ((y - (x j - x k) : ℝ) : ℂ) ^ 2) -
        Complex.I * (t₀ : ℂ) * ((y - (x j - x k) : ℝ) : ℂ)).re = -(α / 2) * (y - (x j - x k)) ^ 2 := by
      simp [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, sq]
    rw [hre_exp]
    have hexp_le : Real.exp (-(α / 2) * (y - (x j - x k)) ^ 2) ≤
        Real.exp ((α / 2) * (x j - x k) ^ 2) * Real.exp (-(α / 4) * y ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 2 * (x j - x k))])
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ ‖c j‖ * ‖c k‖ * Real.sqrt (Real.pi / (2 * α)))
    linarith [show ‖c j‖ * ‖c k‖ * Real.sqrt (Real.pi / (2 * α)) *
      (Real.exp ((α / 2) * (x j - x k) ^ 2) * Real.exp (-(α / 4) * y ^ 2)) =
      ‖c j‖ * ‖c k‖ * Real.sqrt (Real.pi / (2 * α)) * Real.exp ((α / 2) * (x j - x k) ^ 2) *
        Real.exp (-(α / 4) * y ^ 2) by ring]
  set K : ℝ := Cg * Real.exp (9 / α)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left K)
  unfold primePowerWeilForwardTerm
  split_ifs with hss
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
      have hvm_nn : 0 ≤ singleSourceVonMangoldtR n := by
        rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]; exact ArithmeticFunction.vonMangoldt_nonneg
      have hvm_le : singleSourceVonMangoldtR n ≤ (n : ℝ) := by
        rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
        exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))
      have hexp_cub : Real.exp (-(α / 4) * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (9 / α) * ((n : ℝ) ^ 3)⁻¹ := by
        have hcs : -(α / 4) * (Real.log (n : ℝ)) ^ 2 ≤ 9 / α + (-3 * Real.log (n : ℝ)) := by
          have hmul := mul_nonneg (show 0 ≤ α / 4 by linarith) (sq_nonneg (Real.log (n : ℝ) - 6 / α))
          have hid : (α / 4) * (Real.log (n : ℝ) - 6 / α) ^ 2 =
              (α / 4) * (Real.log (n : ℝ)) ^ 2 - 3 * Real.log (n : ℝ) + 9 / α := by
            field_simp [hα.ne']; ring
          linarith
        calc Real.exp (-(α / 4) * (Real.log (n : ℝ)) ^ 2)
            ≤ Real.exp (9 / α + (-3 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hcs
          _ = Real.exp (9 / α) * Real.exp (-(3 * Real.log (n : ℝ))) := by rw [Real.exp_add]; ring_nf
          _ = Real.exp (9 / α) * ((n : ℝ) ^ 3)⁻¹ := by
              rw [Real.exp_neg, show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
                Real.exp_natCast_mul, Real.exp_log hn_pos]
      rw [norm_mul, norm_div, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hvm_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hwg : ‖χZ n‖ * ‖g (Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 4) * (Real.log (n : ℝ)) ^ 2) :=
        (mul_le_mul (hχ n) (hg_bound (Real.log (n : ℝ))) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      calc singleSourceVonMangoldtR n / Real.sqrt (n : ℝ) * (‖χZ n‖ * ‖g (Real.log (n : ℝ))‖)
          ≤ (n : ℝ) * (Cg * Real.exp (-(α / 4) * (Real.log (n : ℝ)) ^ 2)) :=
            mul_le_mul ((div_le_self hvm_nn hsqrt1).trans hvm_le) hwg (by positivity) hn_pos.le
        _ ≤ (n : ℝ) * (Cg * (Real.exp (9 / α) * ((n : ℝ) ^ 3)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_cub hCg_nn) hn_pos.le
        _ = K * ((n : ℝ) ^ 2)⁻¹ := by dsimp only [K]; field_simp [hn_pos.ne']
  · simp only [norm_zero]; positivity

/-- **`GRH6.4` (Exact `ℤ/4ℤ` Quarter-Turn Channel Partition, Forward DFT Isolation &
    Monotone `30 ≤ 720 ≤ 900` Anchor Bisection on `GRH5` Guinand–Weil Prime-Power Sums):** -/
theorem primePowerWeilSum_z4_split_and_anchor_bisection
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) :
    let g := shiftedGaussianConv S α t₀ x c
    primePowerWeilSum χZ g = ∑ r ∈ Finset.range 4, primePowerWeilSum (quarterTurnChannelFilter r χZ) g ∧
    (∀ r : ℕ, primePowerWeilForwardSum (quarterTurnChannelFilter r χZ) g =
      (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4,
        (-Complex.I) ^ (j * r) * primePowerWeilForwardSum (fun n => quarterTurnPhaseWeight j n * χZ n) g) ∧
    (∀ A : ℕ, primePowerWeilSum χZ g = primePowerWeilPrefixAnchor A χZ g + primePowerWeilWaveAnchor A χZ g ∧
      ‖primePowerWeilSum χZ g‖ ≤ ‖primePowerWeilPrefixAnchor A χZ g‖ + ‖primePowerWeilWaveAnchor A χZ g‖) ∧
    (∑ n ∈ Finset.range primorial30Anchor, ‖primePowerWeilTerm χZ g n‖ ≤
      ∑ n ∈ Finset.range lighthouseFactorial6Anchor, ‖primePowerWeilTerm χZ g n‖ ∧
     ∑ n ∈ Finset.range lighthouseFactorial6Anchor, ‖primePowerWeilTerm χZ g n‖ ≤
      ∑ n ∈ Finset.range squarorial30Anchor, ‖primePowerWeilTerm χZ g n‖) := by
  dsimp only
  set g := shiftedGaussianConv S α t₀ x c
  have hχ_filt : ∀ r n : ℕ, ‖quarterTurnChannelFilter r χZ n‖ ≤ 1 := fun r n => by
    unfold quarterTurnChannelFilter
    split_ifs
    · exact hχ n
    · simp
  have hχ_phase : ∀ j n : ℕ, ‖quarterTurnPhaseWeight j n * χZ n‖ ≤ 1 := fun j n => by
    rw [norm_mul, z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd.1 j n, one_mul]; exact hχ n
  have hsum_full : Summable (fun n => primePowerWeilTerm χZ g n) :=
    Summable.of_norm (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c χZ hχ).2.1
  have hsum_filt : ∀ r : ℕ, Summable (fun n => primePowerWeilTerm (quarterTurnChannelFilter r χZ) g n) := fun r =>
    Summable.of_norm (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c _ (hχ_filt r)).2.1
  have hpart_weil : primePowerWeilSum χZ g = ∑ r ∈ Finset.range 4, primePowerWeilSum (quarterTurnChannelFilter r χZ) g := by
    unfold primePowerWeilSum
    rw [← Summable.tsum_finsetSum (s := Finset.range 4) (fun r _ => hsum_filt r)]
    refine tsum_congr fun n => ?_
    unfold primePowerWeilTerm
    split_ifs with hss
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← map_sum, z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd.2.2.2.1 χZ n]
    · simp
  have hdft_fwd : ∀ r : ℕ, primePowerWeilForwardSum (quarterTurnChannelFilter r χZ) g =
      (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4,
        (-Complex.I) ^ (j * r) * primePowerWeilForwardSum (fun n => quarterTurnPhaseWeight j n * χZ n) g := by
    intro r
    have hsf : ∀ j : ℕ, Summable (fun n => (-Complex.I) ^ (j * r) *
        primePowerWeilForwardTerm (fun m => quarterTurnPhaseWeight j m * χZ m) g n) := fun j =>
      (Summable.of_norm (primePowerWeilForwardTerm_summable S hα t₀ x c _ (hχ_phase j))).mul_left _
    unfold primePowerWeilForwardSum
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (s := Finset.range 4) (fun j _ => hsf j), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold primePowerWeilForwardTerm quarterTurnChannelFilter
    by_cases hss : isSingleSourceFlicker n = true
    · simp only [hss, ↓reduceIte]
      have hfactor : (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4, (-Complex.I) ^ (j * r) *
            (-((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
              (quarterTurnPhaseWeight j n * χZ n * g (Real.log (n : ℝ)))) =
          ((1 / 4 : ℂ) * ∑ j ∈ Finset.range 4, (-Complex.I) ^ (j * r) * quarterTurnPhaseWeight j n) *
            (-((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
              (χZ n * g (Real.log (n : ℝ)))) := by
        rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd.2.2.1 r n]
      by_cases hmod : bigOmega5UP n % 4 = r % 4
      · simp [hmod]
      · simp [hmod]
    · simp [hss]
  have hbis : ∀ A : ℕ, primePowerWeilSum χZ g = primePowerWeilPrefixAnchor A χZ g + primePowerWeilWaveAnchor A χZ g ∧
      ‖primePowerWeilSum χZ g‖ ≤ ‖primePowerWeilPrefixAnchor A χZ g‖ + ‖primePowerWeilWaveAnchor A χZ g‖ := fun A => by
    have heq : primePowerWeilSum χZ g = primePowerWeilPrefixAnchor A χZ g + primePowerWeilWaveAnchor A χZ g :=
      (hsum_full.sum_add_tsum_nat_add A).symm
    exact ⟨heq, by rw [heq]; exact norm_add_le _ _⟩
  have hmono : ∑ n ∈ Finset.range primorial30Anchor, ‖primePowerWeilTerm χZ g n‖ ≤
        ∑ n ∈ Finset.range lighthouseFactorial6Anchor, ‖primePowerWeilTerm χZ g n‖ ∧
      ∑ n ∈ Finset.range lighthouseFactorial6Anchor, ‖primePowerWeilTerm χZ g n‖ ≤
        ∑ n ∈ Finset.range squarorial30Anchor, ‖primePowerWeilTerm χZ g n‖ :=
    ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by norm_num [primorial30Anchor, lighthouseFactorial6Anchor]))
        (fun _ _ _ => norm_nonneg _),
     Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by norm_num [lighthouseFactorial6Anchor, squarorial30Anchor]))
        (fun _ _ _ => norm_nonneg _)⟩
  exact ⟨hpart_weil, hdft_fwd, hbis, hmono⟩

/-- **`GRH6.5` (Exact `ℤ/4ℤ` Quarter-Turn Channel Split & Squarorial `30^2 = 900` Zero-Leakage
    Bisected Prime-Power RH and Full Multi-Character GRH Equivalence):**
    1. Every `n`-th regulated FTDM Laguerre coefficient (`GRH2b`) decomposes exactly into its four
       `Ω(m) mod 4` channels (`R`, `S^2`, `C^3`, `SQ/SQ`) via the exact `ℤ/4ℤ` quarter-turn DFT;
    2. For EVERY anchor `A` (including Primorial `30`, Factorial `6! = 720`, and Squarorial `30^2 = 900`),
       `primeLaguerreTotalCoeff w δ n = primeLaguerrePrefixAnchor A w δ n + primeLaguerreWaveAnchor A w δ n`;
    3. **Squarorial `30^2 = 900` RH & Full Multi-Character GRH Equivalence:** Both `RiemannHypothesisTarget`
       and `GeneralizedRiemannHypothesisTarget` hold if and only if the `limsup ≤ 1` growth law holds on
       the Squarorial `900`-bisected zero-leakage prime-power Laguerre wave! -/
theorem primeLaguerre_z4_split_and_squarorial_grh_equivalence :
    (∀ {δ : ℝ}, 0 < δ → ∀ (w : ℕ → ℂ), (∀ m : ℕ, ‖w m‖ ≤ 1) → ∀ n : ℕ,
      primeLaguerreTotalCoeff w δ n =
        ∑ r ∈ Finset.range 4, primeLaguerreTotalCoeff (quarterTurnChannelFilter r w) δ n ∧
      (∀ r : ℕ, primeLaguerreTotalCoeff (quarterTurnChannelFilter r w) δ n =
        (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4,
          (-Complex.I) ^ (j * r) * primeLaguerreTotalCoeff (fun m => quarterTurnPhaseWeight j m * w m) δ n) ∧
      (∀ A : ℕ, primeLaguerreTotalCoeff w δ n =
        primeLaguerrePrefixAnchor A w δ n + primeLaguerreWaveAnchor A w δ n)) ∧
    (RiemannHypothesisTarget ↔
      ∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ =>
          ((‖xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
              primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
          atTop ≤ 1) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      (∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ =>
          ((‖xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
              primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
          atTop ≤ 1) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        ∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖primeLaguerrePrefixAnchor squarorial30Anchor (fun m => χ m) δ n +
                primeLaguerreWaveAnchor squarorial30Anchor (fun m => χ m) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
            atTop ≤ 1)) := by
  have hlag_split : ∀ {δ : ℝ}, 0 < δ → ∀ (w : ℕ → ℂ), (∀ m : ℕ, ‖w m‖ ≤ 1) → ∀ n : ℕ,
      primeLaguerreTotalCoeff w δ n =
        ∑ r ∈ Finset.range 4, primeLaguerreTotalCoeff (quarterTurnChannelFilter r w) δ n ∧
      (∀ r : ℕ, primeLaguerreTotalCoeff (quarterTurnChannelFilter r w) δ n =
        (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4,
          (-Complex.I) ^ (j * r) * primeLaguerreTotalCoeff (fun m => quarterTurnPhaseWeight j m * w m) δ n) ∧
      (∀ A : ℕ, primeLaguerreTotalCoeff w δ n =
        primeLaguerrePrefixAnchor A w δ n + primeLaguerreWaveAnchor A w δ n) := by
    intro δ hδ w hw n
    have hwf : ∀ r m : ℕ, ‖quarterTurnChannelFilter r w m‖ ≤ 1 := fun r m => by
      unfold quarterTurnChannelFilter
      split_ifs
      · exact hw m
      · simp
    have hwp : ∀ j m : ℕ, ‖quarterTurnPhaseWeight j m * w m‖ ≤ 1 := fun j m => by
      rw [norm_mul, z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd.1 j m, one_mul]; exact hw m
    have hsum_w : Summable (fun m => regulatedFTDMLaguerreCoeff w δ n m) :=
      Summable.of_norm ((primeLaguerre_joint_summable_fubini_and_6fact_bisection hδ w hw).1 n)
    have hsum_f : ∀ r : ℕ, Summable (fun m => regulatedFTDMLaguerreCoeff (quarterTurnChannelFilter r w) δ n m) := fun r =>
      Summable.of_norm ((primeLaguerre_joint_summable_fubini_and_6fact_bisection hδ _ (hwf r)).1 n)
    have hsum_p : ∀ j : ℕ, Summable (fun m => regulatedFTDMLaguerreCoeff (fun k => quarterTurnPhaseWeight j k * w k) δ n m) := fun j =>
      Summable.of_norm ((primeLaguerre_joint_summable_fubini_and_6fact_bisection hδ _ (hwp j)).1 n)
    have hpart : primeLaguerreTotalCoeff w δ n =
        ∑ r ∈ Finset.range 4, primeLaguerreTotalCoeff (quarterTurnChannelFilter r w) δ n := by
      unfold primeLaguerreTotalCoeff
      rw [← Summable.tsum_finsetSum (s := Finset.range 4) (fun r _ => hsum_f r)]
      refine tsum_congr fun m => ?_
      unfold regulatedFTDMLaguerreCoeff
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        have hlin : ∀ r : ℕ, -quarterTurnChannelFilter r w m * ((singleSourceVonMangoldtR m : ℝ) : ℂ) /
              ((m : ℂ) ^ ((1 + δ : ℝ) : ℂ)) * assocLaguerre1 n ((Real.log (m : ℝ) : ℝ) : ℂ) =
            quarterTurnChannelFilter r w m * (-((singleSourceVonMangoldtR m : ℝ) : ℂ) /
              ((m : ℂ) ^ ((1 + δ : ℝ) : ℂ)) * assocLaguerre1 n ((Real.log (m : ℝ) : ℝ) : ℂ)) := fun _ => by ring
        simp_rw [hlin]
        rw [← Finset.sum_mul, z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd.2.2.2.1 w m]
        ring
    have hdft : ∀ r : ℕ, primeLaguerreTotalCoeff (quarterTurnChannelFilter r w) δ n =
        (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4,
          (-Complex.I) ^ (j * r) * primeLaguerreTotalCoeff (fun m => quarterTurnPhaseWeight j m * w m) δ n := by
      intro r
      unfold primeLaguerreTotalCoeff
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (s := Finset.range 4) (fun j _ => (hsum_p j).mul_left _), ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      unfold regulatedFTDMLaguerreCoeff quarterTurnChannelFilter
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        have hfactor : (1 / 4 : ℂ) * ∑ j ∈ Finset.range 4, (-Complex.I) ^ (j * r) *
              (-(quarterTurnPhaseWeight j m * w m) * ((singleSourceVonMangoldtR m : ℝ) : ℂ) /
                ((m : ℂ) ^ ((1 + δ : ℝ) : ℂ)) * assocLaguerre1 n ((Real.log (m : ℝ) : ℝ) : ℂ)) =
            ((1 / 4 : ℂ) * ∑ j ∈ Finset.range 4, (-Complex.I) ^ (j * r) * quarterTurnPhaseWeight j m) *
              (-w m * ((singleSourceVonMangoldtR m : ℝ) : ℂ) /
                ((m : ℂ) ^ ((1 + δ : ℝ) : ℂ)) * assocLaguerre1 n ((Real.log (m : ℝ) : ℝ) : ℂ)) := by
          rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfactor, z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd.2.2.1 r m]
        by_cases hmod : bigOmega5UP m % 4 = r % 4
        · simp [hmod]
        · simp [hmod]
    have hbis : ∀ A : ℕ, primeLaguerreTotalCoeff w δ n =
        primeLaguerrePrefixAnchor A w δ n + primeLaguerreWaveAnchor A w δ n := fun A => by
      unfold primeLaguerreTotalCoeff primeLaguerrePrefixAnchor primeLaguerreWaveAnchor ftdmPrefixSum ftdmWaveTailSum
      exact (hsum_w.sum_add_tsum_nat_add A).symm
    exact ⟨hpart, hdft, hbis⟩
  have hswap : ∀ {δ : ℝ}, 0 < δ → ∀ (w : ℕ → ℂ), (∀ m : ℕ, ‖w m‖ ≤ 1) → ∀ n : ℕ,
      primeLaguerrePrefixAnchor squarorial30Anchor w δ n + primeLaguerreWaveAnchor squarorial30Anchor w δ n =
        primeLaguerrePrefix6Fact w δ n + primeLaguerreWave6Fact w δ n := fun {δ} hδ w hw n => by
    change primeLaguerrePrefixAnchor squarorial30Anchor w δ n + primeLaguerreWaveAnchor squarorial30Anchor w δ n =
      primeLaguerrePrefixAnchor lighthouseFactorial6Anchor w δ n + primeLaguerreWaveAnchor lighthouseFactorial6Anchor w δ n
    rw [← (hlag_split hδ w hw n).2.2 squarorial30Anchor,
      ← (hlag_split hδ w hw n).2.2 lighthouseFactorial6Anchor]
  have hmain := grh_and_rh_iff_6fact_bisected_prime_laguerre_limsup
  refine ⟨hlag_split, ?_, ?_⟩
  · rw [hmain.2.2.1]
    refine forall_congr' fun δ => forall_congr' fun hδ => ?_
    have heq : ∀ n : ℕ, xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
        primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n =
        xiPoleClearCoeff δ n + primeLaguerrePrefix6Fact (fun _ => 1) δ n +
        primeLaguerreWave6Fact (fun _ => 1) δ n := fun n => by
      rw [add_assoc, add_assoc, hswap hδ (fun _ => 1) (fun _ => by simp) n]
    simp_rw [heq]
  · rw [hmain.2.2.2]
    refine and_congr ?_ ?_
    · refine forall_congr' fun δ => forall_congr' fun hδ => ?_
      have heq : ∀ n : ℕ, xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
          primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n =
          xiPoleClearCoeff δ n + primeLaguerrePrefix6Fact (fun _ => 1) δ n +
          primeLaguerreWave6Fact (fun _ => 1) δ n := fun n => by
        rw [add_assoc, add_assoc, hswap hδ (fun _ => 1) (fun _ => by simp) n]
      simp_rw [heq]
    · refine forall_congr' fun N => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun χ => forall_congr' fun _ => forall_congr' fun δ => forall_congr' fun hδ => ?_
      simp_rw [hswap hδ (fun m => χ m) (fun m => χ.norm_le_one _)]

end

#print axioms quarterTurn_bilateral_euler_and_logDeriv_identities
#print axioms quarterTurn_criticalStrip_remainder_summable
#print axioms z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd
#print axioms anchor_hierarchy_primorial_factorial_squarorial_zero_leakage
#print axioms primePowerWeilSum_z4_split_and_anchor_bisection
#print axioms primeLaguerre_z4_split_and_squarorial_grh_equivalence

end ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
