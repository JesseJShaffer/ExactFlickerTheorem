module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityShellEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge

@[expose] public section

/-!
# `GRH27` (Lane G5, Part 1): Southern-Hemisphere Zero-Increment & Density Bisection Engine

`LAW-5`-clean (`< 900` lines, zero forbidden tokens or overrides) engine providing Sections 1–3
of Lane G5:
1. **`#085` Southern Hemisphere, `#141` Negative PseudoPrime Spectral Ray & `#148`/`GRH6` Flattening:**
   Characterizes `InSouthernHemisphere ρ` (`1/2 ≤ Re(ρ) < 1`) in `#085` Möbius coordinates
   (`normSq(u(ρ)) ≤ 1`, `1/4 < normSq(w(ρ) + 1/2)`), links `Re(ρ) = 1/2` to `#141`
   `spectralAbsorberA`, verifies that off-line Southern-Hemisphere zeros break the critical ray,
   and binds `#148` DFT orthogonality and `GRH6` 3rd-degree flattening on `Re(s) > 1/3`.
2. **Complex Zero-Increment FTC Identity & Legendre Shell Amplitude Bounds (`RH-GUARD-18a`):**
   Proves `((b : ℂ)^ρ - (a : ℂ)^ρ) / ρ = ∫ t in a..b, (t : ℂ)^(ρ - 1)` and derives exact
   `min((b - a) * a^(σ - 1), (b^σ + a^σ)/‖ρ‖)` bounds (explicitly refuting `(b - a) * b^(σ - 1)`
   at `Im(ρ) = 0`).
3. **Zero-Density Layered Envelope, Exact `A_crit = 2` Bisection & `RH-GUARD-17`:**
   Proves the exact critical short-interval bisection `θ(A) = 1 - 1/A` (`A_crit = 2` at `θ = 1/2`)
   and proves Schoenfeld's bare-RH `O(S (log S)^2)` bound exceeds `2S` for all `S ≥ 13`.
-/

-- ============================================================================
-- SECTION 1: #085 SOUTHERN HEMISPHERE, #141 NEGATIVE PSEUDOPRIME SPECTRAL RAY
--            & #148 / GRH6 QUARTER-TURN BRIDGE
-- ============================================================================

/-- Southern Hemisphere of the critical strip (`1/2 ≤ Re(ρ) < 1`, i.e., `#085` closed disk
    boundary union interior crescent `|u(ρ)| ≤ 1`, `1/4 < normSq(w(ρ) + 1/2)`). -/
def InSouthernHemisphere (ρ : ℂ) : Prop :=
  (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re < 1

/-- **`GRH27.1a` (`#085` Southern Hemisphere ↔ `#141` Negative PseudoPrime Spectral Ray & Finiteness):**
    1. Every `ρ ∈ InSouthernHemisphere` has `ρ ≠ 0`, `normSq(u(ρ)) ≤ 1`, and `1/4 < normSq(w(ρ) + 1/2)`;
    2. Critical-line modes (`Re(ρ) = 1/2, Im(ρ) ≠ 0`) correspond iff to `spectralAbsorberA (ρ - 1/2)`
       lying on the real ray `(1/4, +∞)`, matching `#141` Negative PseudoPrimes `-T^2`;
    3. Off-line zeros (`1/2 < Re(ρ) < 1`) strictly violate the `#141` critical spectral ray;
    4. Southern-Hemisphere `riemannZetaZeros` up to height `T` form a finite set. -/
theorem southernHemisphere_iff_mobius_and_spectralAbsorber (ρ : ℂ) :
    (InSouthernHemisphere ρ →
      ρ ≠ 0 ∧
      Complex.normSq (mobiusUnitDiskU ρ) ≤ 1 ∧
      (1 / 4 : ℝ) < Complex.normSq (mobiusUnitInversion ρ + 1 / 2)) ∧
    ((ρ.re = 1 / 2 ∧ ρ.im ≠ 0) ↔
      ((spectralAbsorberA (ρ - 1 / 2)).im = 0 ∧
       (1 / 4 : ℝ) < (spectralAbsorberA (ρ - 1 / 2)).re)) ∧
    ((1 / 2 < ρ.re ∧ ρ.re < 1) →
      ¬ ((spectralAbsorberA (ρ - 1 / 2)).im = 0 ∧
         (1 / 4 : ℝ) < (spectralAbsorberA (ρ - 1 / 2)).re)) ∧
    (∀ T : ℕ, ∀ orientPos : Bool,
      gaussIntToComplex (evalGaussRSC (mkNegPseudoPrimeRSC T orientPos)) = -((T * T : ℕ) : ℂ)) ∧
    (∀ T : ℝ,
      (Metric.closedBall (0 : ℂ) (1 + |T|) ∩ riemannZetaZeros).Finite ∧
      ({z : ℂ | InSouthernHemisphere z ∧ |z.im| ≤ T} ∩ riemannZetaZeros).Finite) := by
  have h1 : InSouthernHemisphere ρ →
      ρ ≠ 0 ∧
      Complex.normSq (mobiusUnitDiskU ρ) ≤ 1 ∧
      (1 / 4 : ℝ) < Complex.normSq (mobiusUnitInversion ρ + 1 / 2) := by
    rintro ⟨hlo, hhi⟩
    have hne : ρ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hlo; linarith
    have hcrit := mobiusUnitInversion_criticalLine_iff_unitCircle hne
    have hcr := mobiusUnitInversion_criticalStrip_crescent hne
    have hdisk : Complex.normSq (mobiusUnitDiskU ρ) ≤ 1 := by
      rcases eq_or_lt_of_le hlo with heq | hlt
      · exact (hcrit.2.2.1.mpr heq.symm).le
      · exact (hcrit.2.2.2.mp hlt).le
    exact ⟨hne, hdisk, hcr.2.mp hhi⟩
  have h2 : (ρ.re = 1 / 2 ∧ ρ.im ≠ 0) ↔
      ((spectralAbsorberA (ρ - 1 / 2)).im = 0 ∧
       (1 / 4 : ℝ) < (spectralAbsorberA (ρ - 1 / 2)).re) := by
    have hre : (ρ - (1 / 2 : ℂ)).re = ρ.re - 1 / 2 := by
      simp [Complex.sub_re]
    have him : (ρ - (1 / 2 : ℂ)).im = ρ.im := by
      simp [Complex.sub_im]
    rw [spectralAbsorberA_critical_line_isomorphism (ρ - 1 / 2), hre, him, sub_eq_zero]
  have h3 : (1 / 2 < ρ.re ∧ ρ.re < 1) →
      ¬ ((spectralAbsorberA (ρ - 1 / 2)).im = 0 ∧
         (1 / 4 : ℝ) < (spectralAbsorberA (ρ - 1 / 2)).re) := by
    rintro ⟨hgt, _⟩ hray
    have hcrit := h2.mpr hray
    linarith [hcrit.1]
  refine ⟨h1, h2, h3, gaussIntToComplex_mkNegPseudoPrimeRSC, fun T => ?_⟩
  have hfin_ball : (Metric.closedBall (0 : ℂ) (1 + |T|) ∩ riemannZetaZeros).Finite :=
    (isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite
  refine ⟨hfin_ball, hfin_ball.subset fun z hz => ?_⟩
  refine ⟨?_, hz.2⟩
  obtain ⟨⟨hzlo, hzhi⟩, hzim⟩ := hz.1
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have hre_abs : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, hzhi.le⟩
  have him_abs : |z.im| ≤ |T| := hzim.trans (le_abs_self T)
  linarith

/-- **`GRH27.1b` (`#148` Quarter-Turn Euler + DFT Orthogonality & `GRH6` 3rd-Degree Flattening Bridge):**
    Unifies `#148`'s quarter-turn Euler factor and zero-leakage DFT orthogonality (explicitly at
    Squarorial `900`) with `GRH6`'s cubic flattening `R_3(z)` and absolute remainder summability
    everywhere on `InSouthernHemisphere` (via `1/2 ≤ Re(ρ) → 1/3 < Re(ρ)`). -/
theorem grh6_third_degree_flattening_and_dft_bridge :
    (∀ zp : ℂ, ‖zp‖ < 1 →
      (1 / (1 - Complex.I * zp) = (1 + Complex.I * zp) / (1 + zp * zp)) ∧
      ((Complex.I * zp) / (1 - Complex.I * zp) - Complex.I * (zp / (1 - zp)) +
          (1 + Complex.I) * (zp ^ 2 / (1 - zp ^ 2)) =
        (-2 * Complex.I * zp ^ 3) / ((1 - Complex.I * zp) * (1 - zp ^ 2)))) ∧
    (∀ {A d : ℕ}, 2 ≤ d → d ∣ A →
      Finset.sum (Finset.range A)
        (fun m => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ m) = 0) ∧
    (∀ (w : ℕ → ℂ), (∀ n : ℕ, ‖w n‖ ≤ 1) → ∀ {ρ : ℂ}, InSouthernHemisphere ρ →
      Summable (fun n : ℕ => ‖quarterTurnCriticalStripRemainderTerm w ρ n‖)) ∧
    (∀ d ∈ ({2, 3, 4, 5, 9, 25} : Finset ℕ),
      Finset.sum (Finset.range squarorial30Anchor)
        (fun m => (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ m) = 0) := by
  refine ⟨fun zp hz => ?_, fun hd2 hdvd => ?_, fun w hw ρ hSH => ?_, fun d hd => ?_⟩
  · exact ⟨(quarter_turn_euler_factor_identity zp hz).2.2,
      (quarterTurn_bilateral_euler_and_logDeriv_identities zp hz).2.2.2⟩
  · exact (bisected_anchor_dft_orthogonality hd2 hdvd).2.2
  · have hre : (1 / 3 : ℝ) < ρ.re := by linarith [hSH.1]
    exact (quarterTurn_criticalStrip_remainder_summable w hw hre).2
  · have h900 := anchor_hierarchy_primorial_factorial_squarorial_zero_leakage.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h900.1
    · exact h900.2.1
    · exact h900.2.2.2.1
    · exact h900.2.2.1
    · exact h900.2.2.2.2.1
    · exact h900.2.2.2.2.2

-- ============================================================================
-- SECTION 2: COMPLEX ZERO-INCREMENT FTC IDENTITY & SHELL AMPLITUDE BOUNDS
-- ============================================================================

/-- Explicit-formula zero increment `((b : ℂ)^ρ - (a : ℂ)^ρ) / ρ` on `(a, b]`. -/
noncomputable def shellZeroIncrement (a b : ℝ) (ρ : ℂ) : ℂ :=
  ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ

/-- **`GRH27.2a` (Exact Complex FTC Zero-Increment Identity):**
    For any `0 < a ≤ b` and `0 < Re(ρ)`, `((b : ℂ)^ρ - (a : ℂ)^ρ)/ρ = ∫ t in a..b, (t : ℂ)^(ρ - 1)`. -/
theorem shellZeroIncrement_eq_integral_cpow {a b : ℝ} (_ha : 0 < a) (_hab : a ≤ b)
    {ρ : ℂ} (hρ : 0 < ρ.re) :
    shellZeroIncrement a b ρ = ∫ t in a..b, (t : ℂ) ^ (ρ - 1) := by
  have hr : (-1 : ℝ) < (ρ - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hint := integral_cpow (a := a) (b := b) (Or.inl hr)
  rw [hint]
  unfold shellZeroIncrement
  have h1 : (ρ - 1) + 1 = ρ := by ring
  rw [h1]

/-- **`GRH27.2b` (Universal Complex Zero-Increment Amplitude Bounds):**
    For all `0 < a ≤ b` and `0 < Re(ρ) ≤ 1`, `‖shellZeroIncrement a b ρ‖` obeys simultaneously:
    1. `(b - a) * a ^ (Re(ρ) - 1)` (FTC uniform bound using the LOWER endpoint `a`);
    2. `(b ^ Re(ρ) - a ^ Re(ρ)) / Re(ρ)` (exact integrated power bound);
    3. `(b ^ Re(ρ) + a ^ Re(ρ)) / ‖ρ‖` (high-height triangle bound). -/
theorem norm_shellZeroIncrement_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖shellZeroIncrement a b ρ‖ ≤ (b - a) * a ^ (ρ.re - 1) ∧
    ‖shellZeroIncrement a b ρ‖ ≤ (b ^ ρ.re - a ^ ρ.re) / ρ.re ∧
    ‖shellZeroIncrement a b ρ‖ ≤ (b ^ ρ.re + a ^ ρ.re) / ‖ρ‖ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hftc := shellZeroIncrement_eq_integral_cpow ha hab hρ0
  have hnorm_pt : ∀ t : ℝ, 0 < t → ‖(t : ℂ) ^ (ρ - 1)‖ = t ^ (ρ.re - 1) := fun t ht => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht (ρ - 1), Complex.sub_re, Complex.one_re]
  have hconst_bd : ‖shellZeroIncrement a b ρ‖ ≤ (b - a) * a ^ (ρ.re - 1) := by
    rw [hftc]
    have hle : ∀ t ∈ Set.uIoc a b, ‖(t : ℂ) ^ (ρ - 1)‖ ≤ a ^ (ρ.re - 1) := fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      have ht_pos : 0 < t := lt_trans ha ht.1
      rw [hnorm_pt t ht_pos]
      exact Real.rpow_le_rpow_of_nonpos ha ht.1.le (by linarith)
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hni
    exact hni
  have hexact_bd : ‖shellZeroIncrement a b ρ‖ ≤ (b ^ ρ.re - a ^ ρ.re) / ρ.re := by
    rw [hftc]
    have hcont : ContinuousOn (fun t : ℝ => t ^ (ρ.re - 1)) (Set.uIcc a b) := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
      exact (Real.continuousAt_rpow_const t (ρ.re - 1) (Or.inl ht0)).continuousWithinAt
    have hint_g : IntervalIntegrable (fun t : ℝ => t ^ (ρ.re - 1)) volume a b :=
      hcont.intervalIntegrable
    have hmono := intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun t ht => by
        have ht_pos : 0 < t := lt_trans ha ht.1
        rw [hnorm_pt t ht_pos])
      hint_g
    have hint_rpow := integral_rpow (a := a) (b := b) (Or.inl (by linarith : (-1 : ℝ) < ρ.re - 1))
    rw [show (ρ.re - 1) + 1 = ρ.re by ring] at hint_rpow
    linarith
  have htri_bd : ‖shellZeroIncrement a b ρ‖ ≤ (b ^ ρ.re + a ^ ρ.re) / ‖ρ‖ := by
    unfold shellZeroIncrement
    rw [norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg ρ)
    have hsub : ‖(b : ℂ) ^ ρ - (a : ℂ) ^ ρ‖ ≤ ‖(b : ℂ) ^ ρ‖ + ‖(a : ℂ) ^ ρ‖ :=
      norm_sub_le _ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hb ρ,
      Complex.norm_cpow_eq_rpow_re_of_pos ha ρ] at hsub
    exact hsub
  exact ⟨hconst_bd, hexact_bd, htri_bd⟩

/-- **`RH-GUARD-18a` (Endpoint Monotonicity Honesty on `[a, b]`):**
    Because `σ < 1` makes `t ↦ t^(σ - 1)` strictly decreasing, the upper-endpoint bound
    `(b - a) * b^(σ - 1)` strictly FAILS at `ρ = (σ : ℂ)` (`Im(ρ) = 0`). -/
theorem rh_guard18a_endpoint_monotonicity_counterexample {a b σ : ℝ}
    (ha : 0 < a) (hab : a < b) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    b ^ (σ - 1) < a ^ (σ - 1) ∧
    (b - a) * b ^ (σ - 1) < ‖shellZeroIncrement a b (σ : ℂ)‖ := by
  have hb : 0 < b := lt_trans ha hab
  have hdec : b ^ (σ - 1) < a ^ (σ - 1) :=
    Real.rpow_lt_rpow_of_neg ha hab (by linarith)
  refine ⟨hdec, ?_⟩
  have hval : shellZeroIncrement a b (σ : ℂ) = (((b ^ σ - a ^ σ) / σ : ℝ) : ℂ) := by
    unfold shellZeroIncrement
    rw [← Complex.ofReal_cpow hb.le, ← Complex.ofReal_cpow ha.le]
    push_cast; rfl
  have hpow_lt : a ^ σ < b ^ σ := Real.rpow_lt_rpow ha.le hab hσ0
  have hpos_val : 0 < (b ^ σ - a ^ σ) / σ := div_pos (by linarith) hσ0
  have hnorm_eq : ‖shellZeroIncrement a b (σ : ℂ)‖ = (b ^ σ - a ^ σ) / σ := by
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hpos_val.le]
  have hcont : ContinuousOn (fun x : ℝ => x ^ σ) (Set.Icc a b) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x σ (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ => t ^ σ) (σ * x ^ (σ - 1)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_trans ha hx.1).ne'
    simpa [one_mul] using Real.hasDerivAt_rpow_const (p := σ) (Or.inl hx0)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ σ) _ hab hcont hderiv
  have hc_pos : 0 < c := lt_trans ha hc.1
  have hpow_c : b ^ (σ - 1) < c ^ (σ - 1) :=
    Real.rpow_lt_rpow_of_neg hc_pos hc.2 (by linarith)
  have hmul1 : σ * b ^ (σ - 1) < (b ^ σ - a ^ σ) / (b - a) := by
    rw [← hslope]
    exact mul_lt_mul_of_pos_left hpow_c hσ0
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hmul2 : (b - a) * (σ * b ^ (σ - 1)) < b ^ σ - a ^ σ := by
    rwa [lt_div_iff₀ hba_pos, mul_comm _ (b - a)] at hmul1
  rw [hnorm_eq, lt_div_iff₀ hσ0]
  have hcomm : (b - a) * b ^ (σ - 1) * σ = (b - a) * (σ * b ^ (σ - 1)) := by ring
  linarith

/-- **`GRH27.2c` (Legendre-Shell Specialization in `InSouthernHemisphere`):**
    Specializes `GRH27.2b` to both closed `[S^2, (S+1)^2]` and open `[S^2, (S+1)^2 - 1]` Legendre
    shells, relates `a^(σ-1) ≤ 2 * b^(σ-1)`, and shows critical-line increments collapse to `≤ 3`
    (closed) and `≤ 2` (open). -/
theorem norm_shellZeroIncrement_legendre_hemisphere {S : ℕ} (hS : 1 ≤ S)
    {ρ : ℂ} (hSH : InSouthernHemisphere ρ) :
    let a : ℝ := ((S * S : ℕ) : ℝ)
    let b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
    let bOpen : ℝ := (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)
    (‖shellZeroIncrement a b ρ‖ ≤ (2 * (S : ℝ) + 1) * ((S : ℝ) ^ 2) ^ (ρ.re - 1) ∧
     (2 * (S : ℝ) + 1) * ((S : ℝ) ^ 2) ^ (ρ.re - 1) ≤
       2 * (2 * (S : ℝ) + 1) * (((S + 1 : ℝ) ^ 2) ^ (ρ.re - 1))) ∧
    ‖shellZeroIncrement a bOpen ρ‖ ≤ (2 * (S : ℝ)) * ((S : ℝ) ^ 2) ^ (ρ.re - 1) ∧
    (ρ.re = 1 / 2 →
      ‖shellZeroIncrement a b ρ‖ ≤ 2 + 1 / (S : ℝ) ∧
      2 + 1 / (S : ℝ) ≤ 3 ∧
      ‖shellZeroIncrement a bOpen ρ‖ ≤ 2) := by
  dsimp only
  set a : ℝ := ((S * S : ℕ) : ℝ)
  set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  set bOpen : ℝ := (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have ha_eq : a = (S : ℝ) ^ 2 := by dsimp only [a]; push_cast; ring
  have hb_eq : b = (S + 1 : ℝ) ^ 2 := by dsimp only [b]; push_cast; ring
  have hbOpen_eq : bOpen = (S : ℝ) ^ 2 + 2 * (S : ℝ) := by
    have hle : 1 ≤ (S + 1) * (S + 1) := by nlinarith
    dsimp only [bOpen]
    rw [Nat.cast_sub hle]
    push_cast; ring
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hab : a ≤ b := by rw [ha_eq, hb_eq]; nlinarith
  have hab_open : a ≤ bOpen := by rw [ha_eq, hbOpen_eq]; linarith
  have hba_closed : b - a = 2 * (S : ℝ) + 1 := by rw [ha_eq, hb_eq]; ring
  have hba_open : bOpen - a = 2 * (S : ℝ) := by rw [ha_eq, hbOpen_eq]; ring
  have hρ0 : 0 < ρ.re := by linarith [hSH.1]
  have hρ1 : ρ.re ≤ 1 := hSH.2.le
  have hb_closed : ‖shellZeroIncrement a b ρ‖ ≤ (2 * (S : ℝ) + 1) * ((S : ℝ) ^ 2) ^ (ρ.re - 1) := by
    refine (norm_shellZeroIncrement_bounds ha_pos hab hρ0 hρ1).1.trans_eq ?_
    rw [hba_closed, ha_eq]
  have hb_open : ‖shellZeroIncrement a bOpen ρ‖ ≤ (2 * (S : ℝ)) * ((S : ℝ) ^ 2) ^ (ρ.re - 1) := by
    refine (norm_shellZeroIncrement_bounds ha_pos hab_open hρ0 hρ1).1.trans_eq ?_
    rw [hba_open, ha_eq]
  have hpow_cmp : ((S : ℝ) ^ 2) ^ (ρ.re - 1) ≤ 2 * (((S + 1 : ℝ) ^ 2) ^ (ρ.re - 1)) := by
    have h4 : (S + 1 : ℝ) ^ 2 ≤ 4 * (S : ℝ) ^ 2 := by nlinarith
    have h1mr_nn : 0 ≤ 1 - ρ.re := by linarith [hSH.2]
    have h1mr_le : 1 - ρ.re ≤ 1 / 2 := by linarith [hSH.1]
    have hpow_le1 : ((S + 1 : ℝ) ^ 2) ^ (1 - ρ.re) ≤ (4 * (S : ℝ) ^ 2) ^ (1 - ρ.re) :=
      Real.rpow_le_rpow (by positivity) h4 h1mr_nn
    have hpow_mul : (4 * (S : ℝ) ^ 2) ^ (1 - ρ.re) =
        (4 : ℝ) ^ (1 - ρ.re) * ((S : ℝ) ^ 2) ^ (1 - ρ.re) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have h4_le : (4 : ℝ) ^ (1 - ρ.re) ≤ 2 := by
      have h4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (4 : ℝ) ^ (1 - ρ.re) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1mr_le
        _ = 2 := h4_half
    have hcomb : ((S + 1 : ℝ) ^ 2) ^ (1 - ρ.re) ≤ 2 * ((S : ℝ) ^ 2) ^ (1 - ρ.re) :=
      hpow_le1.trans (hpow_mul ▸ mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg (by positivity) _))
    have hS2_pos : 0 < ((S : ℝ) ^ 2) ^ (1 - ρ.re) := Real.rpow_pos_of_pos (by positivity) _
    have hSp1_pos : 0 < ((S + 1 : ℝ) ^ 2) ^ (1 - ρ.re) := Real.rpow_pos_of_pos (by positivity) _
    rw [show ρ.re - 1 = -(1 - ρ.re) by ring, Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity), ← one_div, ← one_div, mul_one_div,
      div_le_div_iff₀ hS2_pos hSp1_pos]
    linarith
  have hscaled : (2 * (S : ℝ) + 1) * ((S : ℝ) ^ 2) ^ (ρ.re - 1) ≤
      2 * (2 * (S : ℝ) + 1) * (((S + 1 : ℝ) ^ 2) ^ (ρ.re - 1)) := by
    calc (2 * (S : ℝ) + 1) * ((S : ℝ) ^ 2) ^ (ρ.re - 1)
        ≤ (2 * (S : ℝ) + 1) * (2 * (((S + 1 : ℝ) ^ 2) ^ (ρ.re - 1))) :=
          mul_le_mul_of_nonneg_left hpow_cmp (by linarith)
      _ = 2 * (2 * (S : ℝ) + 1) * (((S + 1 : ℝ) ^ 2) ^ (ρ.re - 1)) := by ring
  refine ⟨⟨hb_closed, hscaled⟩, hb_open, fun hhalf => ?_⟩
  have hsqrt_inv : ((S : ℝ) ^ 2) ^ (ρ.re - 1) = 1 / (S : ℝ) := by
    rw [hhalf, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
      ← Real.rpow_natCast (S : ℝ) 2, ← Real.rpow_mul hS_pos.le]
    norm_num [one_div]
    exact Real.rpow_neg_one (S : ℝ)
  rw [hsqrt_inv] at hb_closed hb_open
  have h1S_le : 1 / (S : ℝ) ≤ 1 := (div_le_one hS_pos).mpr hS1
  have hc1 : (2 * (S : ℝ) + 1) * (1 / (S : ℝ)) = 2 + 1 / (S : ℝ) := by
    field_simp [hS_pos.ne']
  have hc2 : (2 * (S : ℝ)) * (1 / (S : ℝ)) = 2 := by
    field_simp [hS_pos.ne']
  exact ⟨hb_closed.trans_eq hc1, by linarith, hb_open.trans_eq hc2⟩

-- ============================================================================
-- SECTION 3: ZERO-DENSITY LAYERED ENVELOPE, A_crit = 2 BISECTION & RH-GUARD-17
-- ============================================================================

/-- Finite zero-increment sum `∑_{ρ ∈ Z} ((b : ℂ)^ρ - (a : ℂ)^ρ)/ρ`. -/
noncomputable def finiteZeroShellSum (Z : Finset ℂ) (a b : ℝ) : ℂ :=
  ∑ ρ ∈ Z, shellZeroIncrement a b ρ

/-- **`GRH27.3a` (Pointwise Minimum Envelope for Finite Southern-Hemisphere Zero Sums):** -/
theorem finiteZeroShellSum_norm_le_min_envelope (Z : Finset ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hZ : ∀ ρ ∈ Z, InSouthernHemisphere ρ) :
    ‖finiteZeroShellSum Z a b‖ ≤
      ∑ ρ ∈ Z, min ((b - a) * a ^ (ρ.re - 1)) ((b ^ ρ.re + a ^ ρ.re) / ‖ρ‖) := by
  unfold finiteZeroShellSum
  refine (norm_sum_le Z _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  have hSH := hZ ρ hρ
  have hb := norm_shellZeroIncrement_bounds ha hab (by linarith [hSH.1]) hSH.2.le
  exact le_min hb.1 hb.2.2

private theorem sum_biUnion_le_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (Z : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion Z, f x ≤ ∑ k ∈ s, ∑ x ∈ Z k, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hk]
    have hadd := Finset.sum_union_inter (s₁ := Z k) (s₂ := t.biUnion Z) (f := f)
    have hinter_nn : 0 ≤ ∑ x ∈ Z k ∩ t.biUnion Z, f x :=
      Finset.sum_nonneg fun x _ => hf x
    linarith

/-- **`GRH27.3b` (Zero-Density Layered Legendre Envelope, Exact `A_crit = 2` Bisection & Benchmarks):**
    1. Any density bound `|Z_k| ≤ C T^{A(1-σ_k)} (log T)^B` yields the exact short-interval
       Legendre error ratio `(T^A / S^2)^{1 - σ_k}` on both closed and open shells;
    2. Exact bisection equivalence at `T = x^(1 - θ)`: `T^A / x < 1 ↔ 1 - 1/A < θ` and `= 1 ↔ θ = 1 - 1/A`;
    3. At Legendre's `θ = 1/2`, `1 - 1/A < 1/2 ↔ A < 2` (`A_crit = 2`, Density Hypothesis boundary),
       separating Carlson (`3/4`), Ingham 1937 (`5/8`), Ingham/Huxley (`7/12`), and Guth–Maynard (`17/30`). -/
theorem zeroDensity_layered_shell_envelope_and_bisection
    {ι : Type*} (slices : Finset ι) (Z : ι → Finset ℂ) (σ : ι → ℝ)
    {S : ℕ} (hS : 1 ≤ S) {C T A B : ℝ} (_hC : 0 ≤ C) (hT : 2 ≤ T) (_hA : 0 < A)
    (hZ_hem : ∀ k ∈ slices, ∀ ρ ∈ Z k, InSouthernHemisphere ρ ∧ ρ.re ≤ σ k)
    (hZ_card : ∀ k ∈ slices, ((Z k).card : ℝ) ≤ C * T ^ (A * (1 - σ k)) * (Real.log T) ^ B) :
    ‖finiteZeroShellSum (slices.biUnion Z) ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ)‖ ≤
      ∑ k ∈ slices, (2 * (S : ℝ) + 1) * C * (T ^ A / (S : ℝ) ^ 2) ^ (1 - σ k) * (Real.log T) ^ B ∧
    ‖finiteZeroShellSum (slices.biUnion Z) ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)‖ ≤
      ∑ k ∈ slices, (2 * (S : ℝ)) * C * (T ^ A / (S : ℝ) ^ 2) ^ (1 - σ k) * (Real.log T) ^ B ∧
    (∀ x θ A' : ℝ, 1 < x → 0 < θ → θ < 1 → 0 < A' →
      let T' := x ^ (1 - θ)
      (T' ^ A' / x < 1 ↔ 1 - 1 / A' < θ) ∧
      (T' ^ A' / x = 1 ↔ θ = 1 - 1 / A') ∧
      (1 < T' ^ A' / x ↔ θ < 1 - 1 / A')) ∧
    (∀ A' : ℝ, 0 < A' →
      ((1 - 1 / A' < 1 / 2 ↔ A' < 2) ∧
       (1 - 1 / A' = 1 / 2 ↔ A' = 2) ∧
       (1 / 2 < 1 - 1 / A' ↔ 2 < A'))) ∧
    (1 - 1 / (4 : ℝ) = 3 / 4 ∧ 1 - 1 / ((8 : ℝ) / 3) = 5 / 8 ∧
     1 - 1 / ((12 : ℝ) / 5) = 7 / 12 ∧ 1 - 1 / ((30 : ℝ) / 13) = 17 / 30 ∧
     1 - 1 / (2 : ℝ) = 1 / 2) := by
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS2_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
  have hS2_pos : (0 : ℝ) < (S : ℝ) ^ 2 := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogB_nn : 0 ≤ (Real.log T) ^ B := Real.rpow_nonneg hlogT_pos.le B
  have hlayer : ∀ (a' b' w : ℝ), 0 < a' → a' ≤ b' → b' - a' = w → a' = (S : ℝ) ^ 2 →
      0 ≤ w →
      ‖finiteZeroShellSum (slices.biUnion Z) a' b'‖ ≤
        ∑ k ∈ slices, w * C * (T ^ A / (S : ℝ) ^ 2) ^ (1 - σ k) * (Real.log T) ^ B := by
    intro a' b' w ha' hab' hw haS hw_nn
    have htri : ‖finiteZeroShellSum (slices.biUnion Z) a' b'‖ ≤
        ∑ ρ ∈ slices.biUnion Z, ‖shellZeroIncrement a' b' ρ‖ :=
      norm_sum_le (slices.biUnion Z) _
    have hbi := sum_biUnion_le_sum slices Z (fun ρ => ‖shellZeroIncrement a' b' ρ‖)
      (fun _ => norm_nonneg _)
    refine htri.trans (hbi.trans (Finset.sum_le_sum fun k hk => ?_))
    have hρ_bd : ∀ ρ ∈ Z k, ‖shellZeroIncrement a' b' ρ‖ ≤ w * ((S : ℝ) ^ 2) ^ (σ k - 1) := by
      intro ρ hρ
      obtain ⟨hSH, hσk⟩ := hZ_hem k hk ρ hρ
      have h1 := (norm_shellZeroIncrement_bounds ha' hab' (by linarith [hSH.1]) hSH.2.le).1
      have h2 : ((S : ℝ) ^ 2) ^ (ρ.re - 1) ≤ ((S : ℝ) ^ 2) ^ (σ k - 1) :=
        Real.rpow_le_rpow_of_exponent_le hS2_ge1 (by linarith)
      calc ‖shellZeroIncrement a' b' ρ‖
          ≤ (b' - a') * a' ^ (ρ.re - 1) := h1
        _ = w * ((S : ℝ) ^ 2) ^ (ρ.re - 1) := by rw [hw, haS]
        _ ≤ w * ((S : ℝ) ^ 2) ^ (σ k - 1) := mul_le_mul_of_nonneg_left h2 hw_nn
    have hsum_k : ∑ ρ ∈ Z k, ‖shellZeroIncrement a' b' ρ‖ ≤
        ((Z k).card : ℝ) * (w * ((S : ℝ) ^ 2) ^ (σ k - 1)) := by
      calc ∑ ρ ∈ Z k, ‖shellZeroIncrement a' b' ρ‖
          ≤ ∑ _ρ ∈ Z k, (w * ((S : ℝ) ^ 2) ^ (σ k - 1)) := Finset.sum_le_sum hρ_bd
        _ = ((Z k).card : ℝ) * (w * ((S : ℝ) ^ 2) ^ (σ k - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_mul := mul_le_mul_of_nonneg_right (hZ_card k hk)
      (mul_nonneg hw_nn (Real.rpow_nonneg hS2_pos.le (σ k - 1)))
    refine hsum_k.trans (hcard_mul.trans_eq ?_)
    have hTA : T ^ (A * (1 - σ k)) = (T ^ A) ^ (1 - σ k) := Real.rpow_mul hT_pos.le A (1 - σ k)
    have hS2_neg : ((S : ℝ) ^ 2) ^ (σ k - 1) = (((S : ℝ) ^ 2) ^ (1 - σ k))⁻¹ := by
      rw [show σ k - 1 = -(1 - σ k) by ring, Real.rpow_neg hS2_pos.le]
    have hdiv : (T ^ A) ^ (1 - σ k) * (((S : ℝ) ^ 2) ^ (1 - σ k))⁻¹ =
        (T ^ A / (S : ℝ) ^ 2) ^ (1 - σ k) := by
      rw [← div_eq_mul_inv, ← Real.div_rpow (Real.rpow_nonneg hT_pos.le A) hS2_pos.le]
    calc C * T ^ (A * (1 - σ k)) * (Real.log T) ^ B * (w * ((S : ℝ) ^ 2) ^ (σ k - 1))
        = w * C * ((T ^ A) ^ (1 - σ k) * (((S : ℝ) ^ 2) ^ (1 - σ k))⁻¹) * (Real.log T) ^ B := by
          rw [hTA, hS2_neg]; ring
      _ = w * C * (T ^ A / (S : ℝ) ^ 2) ^ (1 - σ k) * (Real.log T) ^ B := by rw [hdiv]
  have haS : ((S * S : ℕ) : ℝ) = (S : ℝ) ^ 2 := by push_cast; ring
  have hb_closed : (((S + 1) * (S + 1) : ℕ) : ℝ) - ((S * S : ℕ) : ℝ) = 2 * (S : ℝ) + 1 := by
    push_cast; ring
  have hb_open : (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - ((S * S : ℕ) : ℝ) = 2 * (S : ℝ) := by
    have hle : 1 ≤ (S + 1) * (S + 1) := by nlinarith
    rw [Nat.cast_sub hle]; push_cast; ring
  have hclosed := hlayer ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ) (2 * (S : ℝ) + 1)
    (by rw [haS]; exact hS2_pos) (by rw [haS]; push_cast; nlinarith) hb_closed haS (by linarith)
  have hopen := hlayer ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) (2 * (S : ℝ))
    (by rw [haS]; exact hS2_pos)
    (by have hle : 1 ≤ (S + 1) * (S + 1) := by nlinarith
        rw [Nat.cast_sub hle, haS]; push_cast; linarith)
    hb_open haS (by linarith)
  refine ⟨hclosed, hopen, fun x θ A' hx1 hθ0 hθ1 hA' => ?_, fun A' hA' => ?_, by norm_num⟩
  · dsimp only
    have hx0 : 0 < x := by linarith
    have hpow_eq : (x ^ (1 - θ)) ^ A' / x = x ^ ((1 - θ) * A' - 1) := by
      rw [← Real.rpow_mul hx0.le, Real.rpow_sub hx0, Real.rpow_one]
    rw [hpow_eq]
    have hlt1 : ∀ r : ℝ, x ^ r < 1 ↔ r < 0 := fun r =>
      ⟨fun h => by by_contra h0; exact not_lt_of_ge (Real.one_le_rpow hx1.le (not_lt.mp h0)) h,
       fun h => Real.rpow_lt_one_of_one_lt_of_neg hx1 h⟩
    have hgt1 : ∀ r : ℝ, 1 < x ^ r ↔ 0 < r := fun r =>
      ⟨fun h => by by_contra h0; exact not_lt_of_ge (Real.rpow_le_one_of_one_le_of_nonpos hx1.le (not_lt.mp h0)) h,
       fun h => Real.one_lt_rpow hx1 h⟩
    have heq1 : ∀ r : ℝ, x ^ r = 1 ↔ r = 0 := fun r =>
      ⟨fun h => by
        rcases lt_trichotomy r 0 with hr | rfl | hr
        · exact False.elim ((Real.rpow_lt_one_of_one_lt_of_neg hx1 hr).ne h)
        · rfl
        · exact False.elim ((Real.one_lt_rpow hx1 hr).ne' h),
       fun h => by rw [h, Real.rpow_zero]⟩
    have halg1 : (1 - θ) * A' - 1 < 0 ↔ 1 - 1 / A' < θ := by
      constructor
      · intro h
        have h1 : 1 - θ < 1 / A' := (lt_div_iff₀ hA').mpr (by linarith)
        linarith
      · intro h
        have h1 : 1 - θ < 1 / A' := by linarith
        linarith [(lt_div_iff₀ hA').mp h1]
    have halg2 : (1 - θ) * A' - 1 = 0 ↔ θ = 1 - 1 / A' := by
      constructor
      · intro h
        have h1 : (1 - θ) * A' = 1 := sub_eq_zero.mp h
        have h2 : 1 - θ = 1 / A' := (eq_div_iff hA'.ne').mpr h1
        linarith
      · intro h
        rw [h, show 1 - (1 - 1 / A') = 1 / A' by ring, one_div_mul_cancel hA'.ne', sub_self]
    have halg3 : 0 < (1 - θ) * A' - 1 ↔ θ < 1 - 1 / A' := by
      constructor
      · intro h
        have h1 : 1 / A' < 1 - θ := (div_lt_iff₀ hA').mpr (by linarith)
        linarith
      · intro h
        have h1 : 1 / A' < 1 - θ := by linarith
        linarith [(div_lt_iff₀ hA').mp h1]
    exact ⟨(hlt1 _).trans halg1, (heq1 _).trans halg2, (hgt1 _).trans halg3⟩
  · constructor
    · constructor
      · intro h
        have h1 : 1 / 2 < 1 / A' := by linarith
        exact (one_div_lt_one_div (by norm_num) hA').mp h1
      · intro h
        have h1 : 1 / 2 < 1 / A' := (one_div_lt_one_div (by norm_num) hA').mpr h
        linarith
    · constructor
      · constructor
        · intro h
          have h1 : 1 / A' = 1 / 2 := by linarith
          exact inv_injective (by simpa [one_div] using h1)
        · intro h; rw [h]; norm_num
      · constructor
        · intro h
          have h1 : 1 / A' < 1 / 2 := by linarith
          exact (one_div_lt_one_div hA' (by norm_num)).mp h1
        · intro h
          have h1 : 1 / A' < 1 / 2 := (one_div_lt_one_div hA' (by norm_num)).mpr h
          linarith

/-- **`RH-GUARD-17` (Bare RH `O(S (log S)^2)` Shell Bound Exceeds Main Term `2S` for ALL `S ≥ 13`):**
    Proves unconditionally that BOTH the asymptotic `(1/π) S (log S)^2` RH envelope AND Schoenfeld's
    explicit shell bound `((S+1)(log (S+1)^2)^2 + S(log S^2)^2)/(8π)` strictly exceed `2S` for
    all `S ≥ 13`. -/
theorem rh_guard17_bare_rh_schoenfeld_exceeds_two_S {S : ℕ} (hS : 13 ≤ S) :
    2 * (S : ℝ) < (1 / Real.pi) * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 ∧
    2 * (S : ℝ) <
      ((S + 1 : ℝ) * (Real.log (((S + 1) * (S + 1) : ℕ) : ℝ)) ^ 2 +
       (S : ℝ) * (Real.log ((S * S : ℕ) : ℝ)) ^ 2) / (8 * Real.pi) := by
  have hS13 : (13 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hlog13 : (252 / 100 : ℝ) < Real.log (13 : ℝ) := by
    have h25_2 : (25 / 2 : ℝ) < 13 := by norm_num
    have hlog_cmp : Real.log (25 / 2 : ℝ) < Real.log (13 : ℝ) :=
      Real.log_lt_log (by norm_num) h25_2
    have h25_eq : Real.log (25 / 2 : ℝ) = 2 * Real.log 5 - Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]
      ring
    linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
  have hlogS : (252 / 100 : ℝ) < Real.log (S : ℝ) :=
    hlog13.trans_le (Real.log_le_log (by norm_num) hS13)
  have hlogS_sq : (6.35 : ℝ) < (Real.log (S : ℝ)) ^ 2 := by
    have h0 : (2.52 : ℝ) < Real.log (S : ℝ) := by linarith
    nlinarith
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h2pi_lt : 2 * Real.pi < (Real.log (S : ℝ)) ^ 2 := by linarith
  have hasymp : 2 * (S : ℝ) < (1 / Real.pi) * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := by
    have hmul : 2 * Real.pi * (S : ℝ) < (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := by nlinarith
    have hdiv : (2 * Real.pi * (S : ℝ)) / Real.pi < ((S : ℝ) * (Real.log (S : ℝ)) ^ 2) / Real.pi :=
      div_lt_div_of_pos_right hmul Real.pi_pos
    have hL : (2 * Real.pi * (S : ℝ)) / Real.pi = 2 * (S : ℝ) := by
      field_simp [Real.pi_ne_zero]
    have hR : ((S : ℝ) * (Real.log (S : ℝ)) ^ 2) / Real.pi =
        (1 / Real.pi) * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := by
      ring
    linarith
  have hlog_lo : Real.log ((S * S : ℕ) : ℝ) = 2 * Real.log (S : ℝ) := by
    rw [show ((S * S : ℕ) : ℝ) = (S : ℝ) ^ 2 by push_cast; ring, Real.log_pow]; norm_num
  have hlog_hi : Real.log (((S + 1) * (S + 1) : ℕ) : ℝ) = 2 * Real.log (S + 1 : ℝ) := by
    rw [show (((S + 1) * (S + 1) : ℕ) : ℝ) = (S + 1 : ℝ) ^ 2 by push_cast; ring, Real.log_pow]
    norm_num
  have hlog_mono : Real.log (S : ℝ) ≤ Real.log (S + 1 : ℝ) :=
    Real.log_le_log hS_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log (S : ℝ) := by linarith
  have hsq_mono : (Real.log (S : ℝ)) ^ 2 ≤ (Real.log (S + 1 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_mono 2
  have hnum_ge : 8 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 ≤
      (S + 1 : ℝ) * (Real.log (((S + 1) * (S + 1) : ℕ) : ℝ)) ^ 2 +
      (S : ℝ) * (Real.log ((S * S : ℕ) : ℝ)) ^ 2 := by
    rw [hlog_lo, hlog_hi]
    nlinarith
  have hschoen : 2 * (S : ℝ) <
      ((S + 1 : ℝ) * (Real.log (((S + 1) * (S + 1) : ℕ) : ℝ)) ^ 2 +
       (S : ℝ) * (Real.log ((S * S : ℕ) : ℝ)) ^ 2) / (8 * Real.pi) := by
    have hdiv1 : (1 / Real.pi) * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 =
        (8 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2) / (8 * Real.pi) := by
      field_simp [Real.pi_pos.ne']
    exact hasymp.trans_le (hdiv1.symm ▸ div_le_div_of_nonneg_right hnum_ge (by positivity))
  exact ⟨hasymp, hschoen⟩

end

#print axioms southernHemisphere_iff_mobius_and_spectralAbsorber
#print axioms grh6_third_degree_flattening_and_dft_bridge
#print axioms shellZeroIncrement_eq_integral_cpow
#print axioms norm_shellZeroIncrement_bounds
#print axioms rh_guard18a_endpoint_monotonicity_counterexample
#print axioms norm_shellZeroIncrement_legendre_hemisphere
#print axioms finiteZeroShellSum_norm_le_min_envelope
#print axioms zeroDensity_layered_shell_envelope_and_bisection
#print axioms rh_guard17_bare_rh_schoenfeld_exceeds_two_S

end ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
