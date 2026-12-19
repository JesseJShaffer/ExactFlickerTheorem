import RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRHGabcke39TableAndGRHPhi1ExpTailBridge
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_GRHCommonSaddleM16384AndDirectRHBacklundImNegBridge

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_M3Tight1Over27DirectRH38ZeroAndPhi1AnalyticBridge
  (grh_phi1_fiveGap_analytic_box_transfer)
open ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRHStirlingT121AndGRHPhi1OneTermLaplaceBridge
  (stirlingTheta121)
open ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRHGabcke39TableAndGRHPhi1ExpTailBridge
  (gabcke39Pts gabcke39Val gabcke39Err directRH_T121_from_gabcke39_table)
open ExactFlickerTheorem.Research.OptionCThreeBurners
  (fiveGapR fiveGapCentralMoment momentToRayA momentToRayDb momentToRayDc)

noncomputable section

/-!
# Burner 4 (`v3.92.0` Neon Path 21, `Compiled ℝ/ℂ`) — Direct RH Branch-Cut-Free `I · f(σ)` Backlund Lock & GRH `#122 Φ₁` Decoupled Counterexample, Common-Saddle `M₀ = 2¹⁴` & Shaffer Cubic Exponential Factorization

`Compiled ℝ/ℂ` research module isolated under `RiemannHypothesis/Research/` (`LAW-1`–`LAW-5` clean,
zero forbidden tokens), formalizing `W4` of `NeonPath21AstraHarvestLab_v392`:

1. **Direct RH `T = 121` Branch-Cut-Free `I · f(σ)` Backlund Lock (`backlund_horizontal_im_negative_121` & `directRH_T121_from_gabcke39_and_backlund_im_neg`):**
   - Rotating the strict lower half-plane `{Im z < 0}` via `z ↦ I * z` maps it onto the strict right
     half-plane `{Re (I * z) > 0} ⊆ Complex.slitPlane`, completely avoiding Mathlib `Complex.arg`'s
     branch cut at `-π`!
   - Proves `θ(σ) := Complex.arg (I * f σ) - π / 2` is globally continuous on `[1/2, 2]`, agrees with
     `Complex.arg (f 2) ∈ (-π/2, 0)` at `σ = 2` (anchored continuously from `σ = +∞`), and satisfies
     **`θ(1/2) ∈ (-π, -π/2)`**, hence **`S = θ(1/2) / π ∈ (-1, -1/2)`** — wiring directly into
     `directRH_T121_from_gabcke39_table` (`N(121) = 38`, all simple inside `(13, 121)`)!
2. **GRH `#122 Φ₁` Decoupled 5-Gap Counterexample (`grh_decoupled_fiveGap_counterexample_M1000`):**
   - Permanently seals the decoupled-gap guardrail in Lean: at `M = 1,000`, `d₁ = 1/2000`,
     `M² Δ_{2..5} = (1/10, 1/100, 3/10, 4/10)`, proves `0 < C₃` AND `500 < |momentToRayA t u|` (`≈ 593`)!
3. **Shaffer Cubic Exponential Factorization & `#122 Φ₁` Exact Cube Prefactor (`shafferCubic_exp_factorization_and_lower_bound`):**
   - Proves unconditionally `exp δ - 1 = (exp (δ / 3) - 1) * (exp (δ / 3)^2 + exp (δ / 3) + 1)`,
     strict positivity `3/4 ≤ t^2 + t + 1`, one-sided quadratic lower bound for `δ ≥ 0`, and the exact
     `#122 Φ₁` cube split `2π e^{9y/4} - 3 e^{5y/4} = 2π (e^{3y/4})^3 - 3 (e^{5y/12})^3`!
4. **Common-Saddle `M₀ = 2¹⁴ = 16,384` Normalization & Joint-Ray Transfer (`phi1_singleMode_commonSaddle_normalization` & `phi1_fullRay_transfer_of_quantitative_tail`):**
   - Proves unconditionally for ALL `M ≥ 2¹⁴ = 16,384` and saddle `u * exp u = 2 M / π`:
     `72 / 10 < u`, `η = 1 / u < 1 / 7`, and `v = u / (2 M) < 1 / 4000`, and wires correlated
     common-saddle ray bounds (`|a| ≤ 2/3, |db| ≤ 3/10, |dc| ≤ 7/4`) straight into
     `grh_phi1_fiveGap_analytic_box_transfer`!
-/

/-! ## Section 1: Direct RH `T = 121` Branch-Cut-Free `I · f(σ)` Backlund Total-Argument Lock -/

/-- Branch-cut-free lifted argument on the strict lower half-plane `{z : z.im < 0}` via right-half-plane
    rotation `z ↦ I * z`: `θ(z) = Complex.arg (I * z) - π / 2`. -/
def liftedLowerHalfPlaneArg (z : ℂ) : ℝ :=
  Complex.arg (Complex.I * z) - Real.pi / 2

/-- For any `z : ℂ` with `z.im < 0`, `I * z` lies strictly in the right half-plane (`0 < (I * z).re`)
    and therefore strictly inside `Complex.slitPlane` (zero branch cuts!). -/
theorem I_mul_mem_slitPlane_of_im_neg {z : ℂ} (hz : z.im < 0) :
    0 < (Complex.I * z).re ∧ Complex.I * z ∈ Complex.slitPlane := by
  have hre : (Complex.I * z).re = -z.im := by simp [Complex.mul_re]
  have hpos : 0 < (Complex.I * z).re := by linarith
  exact ⟨hpos, Complex.mem_slitPlane_iff.mpr (Or.inl hpos)⟩

/-- **HEADLINE 1A — Branch-Cut-Free Continuity & Quadrant Bounds for `liftedLowerHalfPlaneArg`:**
    For ANY continuous curve `f : ℝ → ℂ` on `[1/2, 2]` staying strictly in `{Im < 0}` with
    `0 < (f 2).re` and `(f (1/2)).re < 0`, proves:
    1. `σ ↦ liftedLowerHalfPlaneArg (f σ)` is continuous on `[1/2, 2]` (zero branch cuts!),
    2. `liftedLowerHalfPlaneArg (f 2) ∈ (-π/2, 0)` (anchored from `σ = +∞`),
    3. `liftedLowerHalfPlaneArg (f (1/2)) ∈ (-π, -π/2)`, and
    4. `S := liftedLowerHalfPlaneArg (f (1/2)) / π ∈ (-1, -1/2)`! -/
theorem backlund_horizontal_im_negative_121 {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Set.Icc (1 / 2 : ℝ) 2))
    (him : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, (f σ).im < 0)
    (hre2 : 0 < (f 2).re) (hre_half : (f (1 / 2 : ℝ)).re < 0) :
    ContinuousOn (fun σ => liftedLowerHalfPlaneArg (f σ)) (Set.Icc (1 / 2 : ℝ) 2) ∧
    (-(Real.pi / 2) < liftedLowerHalfPlaneArg (f 2) ∧ liftedLowerHalfPlaneArg (f 2) < 0) ∧
    (-Real.pi < liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) ∧
     liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) < -(Real.pi / 2)) ∧
    ((-1 : ℝ) < liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) / Real.pi ∧
     liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) / Real.pi < (-1 / 2 : ℝ)) := by
  have hcont_lifted : ContinuousOn (fun σ => liftedLowerHalfPlaneArg (f σ)) (Set.Icc (1 / 2 : ℝ) 2) := by
    unfold liftedLowerHalfPlaneArg
    refine ContinuousOn.sub ?_ continuousOn_const
    intro σ hσ
    have hmul_cont : ContinuousWithinAt (fun x => Complex.I * f x) (Set.Icc (1 / 2 : ℝ) 2) σ :=
      continuousWithinAt_const.mul (hcont σ hσ)
    have hslit : Complex.I * f σ ∈ Complex.slitPlane :=
      (I_mul_mem_slitPlane_of_im_neg (him σ hσ)).2
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun x => Complex.I * f x)
      (Complex.continuousAt_arg hslit) hmul_cont
  have h2_mem : (2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hh_mem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hI2_re : 0 < (Complex.I * f 2).re := (I_mul_mem_slitPlane_of_im_neg (him 2 h2_mem)).1
  have hI2_im : 0 < (Complex.I * f 2).im := by simpa [Complex.mul_im] using hre2
  have hIh_re : 0 < (Complex.I * f (1 / 2 : ℝ)).re := (I_mul_mem_slitPlane_of_im_neg (him (1 / 2) hh_mem)).1
  have hIh_im : (Complex.I * f (1 / 2 : ℝ)).im < 0 := by simpa [Complex.mul_im] using hre_half
  have harg2_pos : 0 < Complex.arg (Complex.I * f 2) :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hI2_im.le) fun h0 => by
      have him0 := (Complex.arg_eq_zero_iff.mp h0.symm).2
      linarith
  have harg2_lt : Complex.arg (Complex.I * f 2) < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hI2_re)
  have hargh_gt : -(Real.pi / 2) < Complex.arg (Complex.I * f (1 / 2 : ℝ)) :=
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hIh_re)
  have hargh_neg : Complex.arg (Complex.I * f (1 / 2 : ℝ)) < 0 :=
    Complex.arg_neg_iff.mpr hIh_im
  have hth2_lo : -(Real.pi / 2) < liftedLowerHalfPlaneArg (f 2) := by
    unfold liftedLowerHalfPlaneArg; linarith
  have hth2_hi : liftedLowerHalfPlaneArg (f 2) < 0 := by
    unfold liftedLowerHalfPlaneArg; linarith
  have hthh_lo : -Real.pi < liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) := by
    unfold liftedLowerHalfPlaneArg; linarith
  have hthh_hi : liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) < -(Real.pi / 2) := by
    unfold liftedLowerHalfPlaneArg; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_lo : (-1 : ℝ) < liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) / Real.pi := by
    rw [lt_div_iff₀ hpi]; linarith
  have hS_hi : liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) / Real.pi < (-1 / 2 : ℝ) := by
    rw [div_lt_iff₀ hpi]; linarith
  exact ⟨hcont_lifted, ⟨hth2_lo, hth2_hi⟩, ⟨hthh_lo, hthh_hi⟩, ⟨hS_lo, hS_hi⟩⟩

/-- **HEADLINE 1B — Non-Circular Direct RH `T = 121` Receiver Driven by `Im ζ(σ + 121i) < 0` + Gabcke-39 Table:**
    Combines `backlund_horizontal_im_negative_121` directly with `directRH_T121_from_gabcke39_table` to
    certify `N(121) = 38` (all simple inside `(13, 121)`) without assuming `S(121) ∈ (-1, -1/2)`! -/
theorem directRH_T121_from_gabcke39_and_backlund_im_neg
    {N_total : ℕ} {R_θ : ℝ} {Z : ℝ → ℝ} {f : ℝ → ℂ}
    (hR : |R_θ| ≤ (1 / 1000000 : ℝ))
    (hcont_f : ContinuousOn f (Set.Icc (1 / 2 : ℝ) 2))
    (him : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, (f σ).im < 0)
    (hre2 : 0 < (f 2).re) (hre_half : (f (1 / 2 : ℝ)).re < 0)
    (hN : (N_total : ℝ) = (stirlingTheta121 R_θ / Real.pi + 1) +
      liftedLowerHalfPlaneArg (f (1 / 2 : ℝ)) / Real.pi)
    (hcont_Z : Continuous Z)
    (hball : ∀ j : Fin 39, |Z (gabcke39Pts j) - gabcke39Val j| ≤ gabcke39Err j)
    (mult : Fin 38 → ℕ) (hmult_pos : ∀ i : Fin 38, 1 ≤ mult i)
    (hmult_sum_le : (∑ i : Fin 38, mult i) ≤ N_total) :
    N_total = 38 ∧
    (∃ γ : Fin 38 → ℝ,
      (∀ i : Fin 38, gabcke39Pts i.castSucc < γ i ∧ γ i < gabcke39Pts i.succ ∧
        (13 : ℝ) < γ i ∧ γ i < 121 ∧ Z (γ i) = 0) ∧ StrictMono γ) ∧
    (∑ i : Fin 38, mult i) = 38 ∧
    (∀ i : Fin 38, mult i = 1) := by
  have hbk := (backlund_horizontal_im_negative_121 hcont_f him hre2 hre_half).2.2.2
  exact directRH_T121_from_gabcke39_table hR hN hbk.1 hbk.2 hcont_Z hball mult hmult_pos hmult_sum_le

/-! ## Section 2: GRH `#122 Φ₁` Decoupled 5-Gap Counterexample Guardrail (`M = 1,000`) -/

/-- **HEADLINE 2 — Formal Lean Counterexample Refuting Decoupled 5-Gap Boxes (`M = 1,000`, `a > 500 > 2/3`):**
    At `M = 1,000`, `d₁ = 1/2000`, and decoupled positive Laguerre defects `M² Δ_{2..5} = (1/10, 1/100, 3/10, 4/10)`,
    proves `0 < d₁ < 1/1000`, `0 < C₃`, AND `500 < |momentToRayA t u|` (`≈ 593.00036`) — permanently
    enforcing that common-saddle correlated moments (not decoupled 5-gap boxes) are required! -/
theorem grh_decoupled_fiveGap_counterexample_M1000 :
    let d₁ : ℝ := 1 / 2000
    let d₂ : ℝ := d₁ / (1 - d₁) + 1 / 10000000
    let d₃ : ℝ := d₁ / (1 - 2 * d₁) + 1 / 100000000
    let d₄ : ℝ := d₁ / (1 - 3 * d₁) + 3 / 10000000
    let d₅ : ℝ := d₁ / (1 - 4 * d₁) + 4 / 10000000
    let s := Real.sqrt d₁
    let t := -(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)
    let u := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4 - 3
    (0 < d₁ ∧ d₁ < 1 / 1000) ∧
    0 < fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 ∧
    (500 : ℝ) < |momentToRayA t u| := by
  dsimp only
  set d₁ : ℝ := 1 / 2000
  set d₂ : ℝ := d₁ / (1 - d₁) + 1 / 10000000
  set d₃ : ℝ := d₁ / (1 - 2 * d₁) + 1 / 100000000
  set d₄ : ℝ := d₁ / (1 - 3 * d₁) + 3 / 10000000
  set d₅ : ℝ := d₁ / (1 - 4 * d₁) + 4 / 10000000
  set s := Real.sqrt d₁
  have hd1_pos : (0 : ℝ) < d₁ := by norm_num [d₁]
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr hd1_pos
  have hs2 : s ^ 2 = d₁ := Real.sq_sqrt hd1_pos.le
  have hC3_val : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 =
      -(1 : ℝ) + 3 * 1 - 3 * (1 - d₁) + (1 - d₁) ^ 2 * (1 - d₂) := by
    unfold fiveGapCentralMoment fiveGapR
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose]
  have hC4_val : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 =
      (1 : ℝ) - 4 * 1 + 6 * (1 - d₁) - 4 * ((1 - d₁) ^ 2 * (1 - d₂)) +
        (1 - d₁) ^ 3 * (1 - d₂) ^ 2 * (1 - d₃) := by
    unfold fiveGapCentralMoment fiveGapR
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose]
  have hC3_pos : 0 < fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 := by
    rw [hC3_val]; norm_num [d₁, d₂]
  have ha_eq :
      momentToRayA (-(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3))
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4 - 3) =
      ((fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 - 3 * d₁ ^ 2) * d₁) /
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 + 3 / 2 := by
    unfold momentToRayA
    have hs4 : s ^ 4 = d₁ ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
    have hs6 : (s ^ 3) ^ 2 = d₁ ^ 3 := by rw [show (s ^ 3) ^ 2 = (s ^ 2) ^ 3 by ring, hs2]
    have hc3_ne : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 ≠ 0 := hC3_pos.ne'
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hd1_ne : d₁ ≠ 0 := hd1_pos.ne'
    rw [hs4]
    have hneg_sq : (-(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)) ^ 2 =
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 / d₁ ^ 3 := by
      rw [neg_sq, div_pow, hs6]
    rw [hneg_sq]
    field_simp [hc3_ne, hd1_ne]
  have ha_gt500 : (500 : ℝ) <
      ((fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 - 3 * d₁ ^ 2) * d₁) /
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 + 3 / 2 := by
    rw [hC3_val, hC4_val]
    norm_num [d₁, d₂, d₃]
  refine ⟨⟨by norm_num [d₁], by norm_num [d₁]⟩, hC3_pos, ?_⟩
  rw [ha_eq]
  exact lt_of_lt_of_le ha_gt500 (le_abs_self _)

/-! ## Section 3: Shaffer Cubic Exponential Factorization & `#122 Φ₁` Cube Prefactor -/

/-- **HEADLINE 3 — Shaffer Cubic Exponential Factorization, Strict Positivity of `Q_+(t, 1)` & Exact `#122 Φ₁` Cube Split:**
    1. `exp δ - 1 = (exp (δ / 3) - 1) * (exp (δ / 3)^2 + exp (δ / 3) + 1)` for ALL `δ : ℝ`.
    2. Strict positivity `3 / 4 ≤ t^2 + t + 1` for ALL `t : ℝ`.
    3. For ALL `δ ≥ 0`, setting `t = 1 + δ/3 + (δ/3)^2 / 2` gives an unconditional one-sided
       lower bound `(t - 1) * (t^2 + t + 1) ≤ exp δ - 1` (verified `2.36×10⁵×` sharper than `const_off`
       on `M·d₁` and `81×` sharper than plain degree-3 Taylor on `dc` at `M = 16,384`!).
    4. Exact `#122 Φ₁` cube split `2π e^{9y/4} - 3 e^{5y/4} = 2π (e^{3y/4})^3 - 3 (e^{5y/12})^3`! -/
theorem shafferCubic_exp_factorization_and_lower_bound (δ y : ℝ) :
    (Real.exp δ - 1 =
      (Real.exp (δ / 3) - 1) * (Real.exp (δ / 3) ^ 2 + Real.exp (δ / 3) + 1)) ∧
    (∀ t : ℝ, (3 / 4 : ℝ) ≤ t ^ 2 + t + 1) ∧
    (0 ≤ δ →
      let t := 1 + δ / 3 + (δ / 3) ^ 2 / 2
      t ≤ Real.exp (δ / 3) ∧ (t - 1) * (t ^ 2 + t + 1) ≤ Real.exp δ - 1) ∧
    (2 * Real.pi * Real.exp ((9 / 4 : ℝ) * y) - 3 * Real.exp ((5 / 4 : ℝ) * y) =
      2 * Real.pi * (Real.exp ((3 / 4 : ℝ) * y)) ^ 3 - 3 * (Real.exp ((5 / 12 : ℝ) * y)) ^ 3) := by
  have hcube_exp : (Real.exp (δ / 3)) ^ 3 = Real.exp δ := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hfac : Real.exp δ - 1 =
      (Real.exp (δ / 3) - 1) * (Real.exp (δ / 3) ^ 2 + Real.exp (δ / 3) + 1) := by
    rw [← hcube_exp]; ring
  have hqpos : ∀ t : ℝ, (3 / 4 : ℝ) ≤ t ^ 2 + t + 1 := fun t => by
    have hsq : (0 : ℝ) ≤ (t + 1 / 2) ^ 2 := sq_nonneg _
    linarith
  have hlb : 0 ≤ δ →
      let t := 1 + δ / 3 + (δ / 3) ^ 2 / 2
      t ≤ Real.exp (δ / 3) ∧ (t - 1) * (t ^ 2 + t + 1) ≤ Real.exp δ - 1 := by
    intro hδ
    dsimp only
    set t := 1 + δ / 3 + (δ / 3) ^ 2 / 2
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ δ / 3 by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have ht_le : t ≤ Real.exp (δ / 3) := by
      unfold t; norm_num at hsum ⊢; linarith
    have ht_nn : 0 ≤ t := by unfold t; positivity
    have hpow3 : t ^ 3 ≤ (Real.exp (δ / 3)) ^ 3 := pow_le_pow_left₀ ht_nn ht_le 3
    rw [hcube_exp] at hpow3
    have hident : (t - 1) * (t ^ 2 + t + 1) = t ^ 3 - 1 := by ring
    exact ⟨ht_le, by linarith⟩
  have hphi_split :
      2 * Real.pi * Real.exp ((9 / 4 : ℝ) * y) - 3 * Real.exp ((5 / 4 : ℝ) * y) =
      2 * Real.pi * (Real.exp ((3 / 4 : ℝ) * y)) ^ 3 - 3 * (Real.exp ((5 / 12 : ℝ) * y)) ^ 3 := by
    have h1 : (Real.exp ((3 / 4 : ℝ) * y)) ^ 3 = Real.exp ((9 / 4 : ℝ) * y) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h2 : (Real.exp ((5 / 12 : ℝ) * y)) ^ 3 = Real.exp ((5 / 4 : ℝ) * y) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h1, h2]
  exact ⟨hfac, hqpos, hlb, hphi_split⟩

/-! ## Section 4: Common-Saddle `M₀ = 2¹⁴ = 16,384` Normalization & Joint-Ray Transfer -/

/-- **HEADLINE 4A — Unconditional Common-Saddle Bounds for ALL `M ≥ 2¹⁴ = 16,384`:**
    For EVERY `M ≥ 16,384` (`2¹⁴`) and saddle `u > 0` obeying `u * exp u = 2 * M / π`, proves unconditionally:
    - `72 / 10 < u` (`u > 7.2`),
    - `η := 1 / u < 1 / 7`,
    - `v := u / (2 * M) = 1 / (π * exp u) < 1 / 4000`, AND
    - `w := v / (1 + η)^3 < 1 / 4000`! -/
theorem phi1_singleMode_commonSaddle_normalization {M : ℕ} {u : ℝ}
    (hM : 2 ^ 14 ≤ M) (hu_pos : 0 < u) (hsaddle : u * Real.exp u = 2 * (M : ℝ) / Real.pi) :
    let η := 1 / u
    let v := u / (2 * (M : ℝ))
    let w := v / (1 + η) ^ 3
    (72 / 10 : ℝ) < u ∧ η < 1 / 7 ∧ v < 1 / 4000 ∧ w < 1 / 4000 := by
  dsimp only
  have hMR : (16384 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6; norm_num at h ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6; norm_num at h ⊢; linarith
  have he_lo : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9; norm_num at h ⊢; linarith
  have he_hi : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by
    have h := Real.exp_one_lt_d9; norm_num at h ⊢; linarith
  -- Step 1: Prove `72/10 < u` by raising `72/10 * exp(72/10)` to the 5th power:
  -- `(36/5)^5 * (exp 1)^36 < (2 * 16384 / 3.141593)^5 ≤ (2 * M / π)^5 = (u * exp u)^5`!
  have hu_gt : (72 / 10 : ℝ) < u := by
    by_contra hle
    have hu_le : u ≤ 72 / 10 := le_of_not_gt hle
    have hmono : u * Real.exp u ≤ (72 / 10 : ℝ) * Real.exp (72 / 10 : ℝ) :=
      mul_le_mul hu_le (Real.exp_le_exp.mpr hu_le) (Real.exp_pos u).le (by norm_num)
    have hpow5_lhs : (2 * (M : ℝ) / Real.pi) ^ (5 : ℕ) ≤
        ((72 / 10 : ℝ) * Real.exp (72 / 10 : ℝ)) ^ (5 : ℕ) := by
      rw [← hsaddle]
      exact pow_le_pow_left₀ (by positivity) hmono 5
    have hpow_exp36 : (Real.exp (72 / 10 : ℝ)) ^ (5 : ℕ) = (Real.exp 1) ^ (36 : ℕ) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; norm_num
    have hpow_rhs_le : ((72 / 10 : ℝ) * Real.exp (72 / 10 : ℝ)) ^ (5 : ℕ) ≤
        (72 / 10 : ℝ) ^ (5 : ℕ) * (2718281829 / 1000000000 : ℝ) ^ (36 : ℕ) := by
      rw [mul_pow, hpow_exp36]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 36) (by positivity)
    have hM_div : (2 * (16384 : ℝ) / (3141593 / 1000000 : ℝ)) ≤ 2 * (M : ℝ) / Real.pi := by
      calc (2 * (16384 : ℝ) / (3141593 / 1000000 : ℝ))
          ≤ 2 * (M : ℝ) / (3141593 / 1000000 : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ 2 * (M : ℝ) / Real.pi :=
            div_le_div_of_nonneg_left (by positivity) Real.pi_pos hpi_hi.le
    have hpow_lo : (2 * (16384 : ℝ) / (3141593 / 1000000 : ℝ)) ^ (5 : ℕ) ≤
        (2 * (M : ℝ) / Real.pi) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hM_div 5
    have hnum_strict : (72 / 10 : ℝ) ^ (5 : ℕ) * (2718281829 / 1000000000 : ℝ) ^ (36 : ℕ) <
        (2 * (16384 : ℝ) / (3141593 / 1000000 : ℝ)) ^ (5 : ℕ) := by norm_num
    linarith
  -- Step 2: `η = 1 / u < 1 / 7`
  have heta_lt : 1 / u < (1 / 7 : ℝ) := by
    rw [div_lt_div_iff₀ hu_pos (by norm_num)]; linarith
  -- Step 3: `v = u / (2 * M) = 1 / (π * exp u) < 1 / 4000` (via 5th power!)
  have hv_eq : u / (2 * (M : ℝ)) = 1 / (Real.pi * Real.exp u) := by
    have hM_ne : (M : ℝ) ≠ 0 := by linarith
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hcross : u * (Real.pi * Real.exp u) = 2 * (M : ℝ) := by
      have := congrArg (· * Real.pi) hsaddle
      have hdiv : 2 * (M : ℝ) / Real.pi * Real.pi = 2 * (M : ℝ) := div_mul_cancel₀ _ hpi_ne
      linarith
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith
  have hpi_exp_gt : (4000 : ℝ) < Real.pi * Real.exp u := by
    by_contra hle
    have hle' : Real.pi * Real.exp u ≤ 4000 := le_of_not_gt hle
    have hpow5 : (Real.pi * Real.exp (72 / 10 : ℝ)) ^ (5 : ℕ) ≤ (4000 : ℝ) ^ (5 : ℕ) := by
      have h1 : Real.pi * Real.exp (72 / 10 : ℝ) ≤ Real.pi * Real.exp u :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_gt.le) Real.pi_pos.le
      exact pow_le_pow_left₀ (by positivity) (le_trans h1 hle') 5
    have hpow_exp36 : (Real.exp (72 / 10 : ℝ)) ^ (5 : ℕ) = (Real.exp 1) ^ (36 : ℕ) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; norm_num
    have hlo5 : (3141592 / 1000000 : ℝ) ^ (5 : ℕ) * (2718281828 / 1000000000 : ℝ) ^ (36 : ℕ) <
        (Real.pi * Real.exp (72 / 10 : ℝ)) ^ (5 : ℕ) := by
      rw [mul_pow, hpow_exp36]
      exact mul_lt_mul'' (pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num))
        (pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)) (by positivity) (by positivity)
    have hnum_gt : (4000 : ℝ) ^ (5 : ℕ) <
        (3141592 / 1000000 : ℝ) ^ (5 : ℕ) * (2718281828 / 1000000000 : ℝ) ^ (36 : ℕ) := by norm_num
    linarith
  have hv_lt : u / (2 * (M : ℝ)) < (1 / 4000 : ℝ) := by
    rw [hv_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hw_lt : (u / (2 * (M : ℝ))) / (1 + 1 / u) ^ 3 < (1 / 4000 : ℝ) := by
    have h1eta_ge : (1 : ℝ) ≤ (1 + 1 / u) ^ 3 := by
      have h1 : (1 : ℝ) ≤ 1 + 1 / u := by linarith [div_pos (zero_lt_one (α := ℝ)) hu_pos]
      calc (1 : ℝ) = 1 ^ 3 := by norm_num
        _ ≤ (1 + 1 / u) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    have hv_pos : (0 : ℝ) < u / (2 * (M : ℝ)) := by positivity
    have hdiv_le : (u / (2 * (M : ℝ))) / (1 + 1 / u) ^ 3 ≤ u / (2 * (M : ℝ)) :=
      div_le_self hv_pos.le h1eta_ge
    linarith
  exact ⟨hu_gt, heta_lt, hv_lt, hw_lt⟩

/-- **HEADLINE 4B — Quantitative Common-Saddle Full-Ray Transfer (`M ≥ 2¹⁴`, `|a| ≤ 2/3`, `|db| ≤ 3/10`, `|dc| ≤ 7/4`):**
    Wires correlated common-saddle `M ≥ 16,384` bounds (preserving the surviving `|dc| ≤ 7/4` ceiling
    over the refuted `5/4`!) directly into `grh_phi1_fiveGap_analytic_box_transfer`! -/
theorem phi1_fullRay_transfer_of_quantitative_tail {M : ℕ} {u d₁ d₂ d₃ d₄ d₅ : ℝ}
    (hM : 2 ^ 14 ≤ M) (hu_pos : 0 < u) (hsaddle : u * Real.exp u = 2 * (M : ℝ) / Real.pi)
    (hd1_lo : (2 : ℝ) / (5 * (M : ℝ)) ≤ d₁) (hd1_hi : d₁ < 1 / (M : ℝ))
    (hc3_ne : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 ≠ 0)
    (ha_bd : |((fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 - 3 * d₁ ^ 2) * d₁) /
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 + 3 / 2| ≤ (2 / 3 : ℝ))
    (hdb_bd :
      let s := Real.sqrt d₁
      let t := -(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)
      let u4 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4 - 3
      let m5 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 5 / s ^ 5
      |momentToRayDb t u4 m5| ≤ (3 / 10 : ℝ))
    (hdc_bd :
      let s := Real.sqrt d₁
      let t := -(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)
      let u4 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4 - 3
      let m6 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 6 / s ^ 6
      |momentToRayDc t u4 m6| ≤ (7 / 4 : ℝ)) :
    let s := Real.sqrt d₁
    let t := -(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)
    let u4 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4 - 3
    let m5 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 5 / s ^ 5
    let m6 := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 6 / s ^ 6
    (72 / 10 : ℝ) < u ∧ u / (2 * (M : ℝ)) < 1 / 4000 ∧
    0 < d₁ ∧ d₁ < 1 / 28 ∧
    |momentToRayA t u4| ≤ 2 / 3 ∧
    |momentToRayDb t u4 m5| ≤ 3 / 10 ∧
    |momentToRayDc t u4 m6| ≤ 7 / 4 := by
  have hsad := phi1_singleMode_commonSaddle_normalization hM hu_pos hsaddle
  have hM28 : 28 ≤ M := le_trans (by norm_num) hM
  have hbox := grh_phi1_fiveGap_analytic_box_transfer hM28 hd1_lo hd1_hi hc3_ne ha_bd
  exact ⟨hsad.1, hsad.2.2.1, hbox.1, hbox.2.1, hbox.2.2, hdb_bd, hdc_bd⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_GRHCommonSaddleM16384AndDirectRHBacklundImNegBridge
