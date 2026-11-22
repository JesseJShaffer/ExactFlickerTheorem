module

public import RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge

@[expose] public section

-- ============================================================================
-- SECTION 1: STRICT POSITIVITY & CAUCHY-SCHWARZ LOG-CONVEXITY (`RH-GUARD-09`)
-- ============================================================================

/-- Helper: Cauchy–Schwarz `M_{n+1}^2 ≤ M_n * M_{n+2}` for any nonnegative weight `w` on `Ioi 0`. -/
private theorem moment_sq_le_mul_of_nonneg {w : ℝ → ℝ} (hw : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u)
    {n : ℕ}
    (h0 : IntegrableOn (fun u : ℝ => u ^ (2 * n) * w u) (Set.Ioi 0))
    (h1 : IntegrableOn (fun u : ℝ => u ^ (2 * (n + 1)) * w u) (Set.Ioi 0))
    (h2 : IntegrableOn (fun u : ℝ => u ^ (2 * (n + 2)) * w u) (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * w u) ^ 2 ≤
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * w u) *
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 2)) * w u) := by
  let A := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * w u
  let B := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * w u
  let C := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 2)) * w u
  change B ^ 2 ≤ A * C
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
    have h01 : IntegrableOn (fun u : ℝ => t ^ 2 * (u ^ (2 * n) * w u) +
        (2 * t) * (u ^ (2 * (n + 1)) * w u)) (Set.Ioi 0) :=
      (h0.const_mul (t ^ 2)).add (h1.const_mul (2 * t))
    have hcomb : A * t ^ 2 + 2 * B * t + C =
        ∫ u in Set.Ioi (0 : ℝ), (t * u ^ n + u ^ (n + 2)) ^ 2 * w u := by
      dsimp only [A, B, C]
      rw [mul_comm _ (t ^ 2), ← integral_const_mul,
        show 2 * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * w u) * t =
          (2 * t) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * w u by ring,
        ← integral_const_mul, ← integral_add (h0.const_mul (t ^ 2)) (h1.const_mul (2 * t)),
        ← integral_add h01 h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hp1 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      have hp2 : u ^ (2 * (n + 1)) = u ^ n * u ^ (n + 2) := by rw [← pow_add]; congr 1; ring
      have hp3 : u ^ (2 * (n + 2)) = (u ^ (n + 2)) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hp1, hp2, hp3]; ring
    rw [hcomb]
    exact setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hw u hu)
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hw u hu)
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by
      have := hquad t; rw [hA0, zero_mul, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hB
      have h1 := hlin (-(C + 1) / (2 * B))
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hB)] at h1; linarith
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Helper: strict positivity of `∫_{u > 0} u^{2n} Φ(u) du` for continuous positive integrable `Φ`. -/
private theorem setIntegral_Ioi_pow_pos {Φ : ℝ → ℝ} {n : ℕ}
    (hcont : ContinuousOn Φ (Set.Ioi 0)) (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u)
    (hint : IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioi 0)) :
    0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u := by
  have hcont_f : ContinuousOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioi 0) :=
    (continuous_pow (2 * n)).continuousOn.mul hcont
  have hf_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < u ^ (2 * n) * Φ u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u hu)
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ (hcont_f.mono hsub)
  let c : ℝ := u₀ ^ (2 * n) * Φ u₀
  have hc : 0 < c := hf_pos u₀ (hsub hu₀_mem)
  have hmono : (∫ u in Set.Icc (1 : ℝ) 2, u ^ (2 * n) * Φ u) ≤
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u :=
    setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hf_pos u hu).le)
      (Eventually.of_forall hsub)
  have hlow : c ≤ ∫ u in Set.Icc (1 : ℝ) 2, u ^ (2 * n) * Φ u := by
    have hconst : (∫ _ in Set.Icc (1 : ℝ) 2, c) = c := by simp; ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Icc
      (fun u hu => hu₀_min hu)
  linarith

/-- **`GRH4a.3` (Strict Positivity & `RH-GUARD-09` Raw-Moment Log-Convexity Receipt):**
    1. `0 < xiPolyaMoments n` and `0 < xiPolyaJensenGamma n` for all `n : ℕ`;
    2. Raw Pólya moments `xiPolyaMoments` are log-convex (`M_{n+1}^2 ≤ M_n * M_{n+2}`);
    3. Raw `#122` absorber moments `xiRawAbsorberMoments` are log-convex (`M_{n+1}^2 ≤ M_n * M_{n+2}`),
       formally certifying `RH-GUARD-09` (Cauchy–Schwarz yields the opposite direction from Turán!). -/
theorem xiPolyaJensenGamma_pos_and_raw_moments_logConvex (n : ℕ) :
    0 < xiPolyaMoments n ∧
    0 < xiPolyaJensenGamma n ∧
    xiPolyaMoments (n + 1) ^ 2 ≤ xiPolyaMoments n * xiPolyaMoments (n + 2) ∧
    xiRawAbsorberMoments (n + 1) ^ 2 ≤ xiRawAbsorberMoments n * xiRawAbsorberMoments (n + 2) := by
  have hcont_phi : Continuous polyaKernelPhi :=
    continuous_iff_continuousAt.mpr fun u => (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u).continuousAt
  have hmom_pos : 0 < xiPolyaMoments n :=
    setIntegral_Ioi_pow_pos hcont_phi.continuousOn
      (fun u _ => polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)
      (polyaKernelPhi_integrable_and_tendsto (2 * n)).1
  have hgam_pos : 0 < xiPolyaJensenGamma n := by
    unfold xiPolyaJensenGamma
    have h1 : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h2 : (0 : ℝ) < (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * n)
    positivity
  have hphi_lc : xiPolyaMoments (n + 1) ^ 2 ≤ xiPolyaMoments n * xiPolyaMoments (n + 2) :=
    moment_sq_le_mul_of_nonneg (fun u _ => (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le)
      (polyaKernelPhi_integrable_and_tendsto (2 * n)).1
      (polyaKernelPhi_integrable_and_tendsto (2 * (n + 1))).1
      (polyaKernelPhi_integrable_and_tendsto (2 * (n + 2))).1
  have hraw_lc : xiRawAbsorberMoments (n + 1) ^ 2 ≤ xiRawAbsorberMoments n * xiRawAbsorberMoments (n + 2) := by
    rw [(polyaKernelPhi_integrable_and_tendsto n).2.2.2.2.2,
      (polyaKernelPhi_integrable_and_tendsto (n + 1)).2.2.2.2.2,
      (polyaKernelPhi_integrable_and_tendsto (n + 2)).2.2.2.2.2]
    nlinarith [moment_sq_le_mul_of_nonneg (polyaKernelPhi_integrable_and_tendsto 0).2.2.2.2.1
      (polyaKernelPhi_integrable_and_tendsto n).2.2.2.1
      (polyaKernelPhi_integrable_and_tendsto (n + 1)).2.2.2.1
      (polyaKernelPhi_integrable_and_tendsto (n + 2)).2.2.2.1]
  exact ⟨hmom_pos, hgam_pos, hphi_lc, hraw_lc⟩

-- ============================================================================
-- SECTION 2: 1D CHEBYSHEV RADIAL LOG-SLOPE MOMENT ENGINE (`GRH4a.4`)
-- ============================================================================

/-- **`GRH4a.4` (1D Chebyshev Radial Log-Slope Moment Engine → All-`n` Degree-2 Turán Hyperbolicity):**
    For ANY positive `C¹` rapidly-decaying kernel `Φ : ℝ → ℝ` on `(0, ∞)` whose radial log-slope
    `F(u) = -Φ'(u) / (u * Φ(u))` is monotone non-decreasing on `(0, ∞)`, its normalized moments
    `γ n = (n! / (2n)!) * ∫_{u > 0} u^{2n} Φ(u) du` satisfy Turán's inequality `γ n * γ (n + 2) ≤ γ (n + 1)^2`
    AND `#123`'s `IsHyperbolicRealPoly (jensenPoly γ 2 n)` for EVERY `n : ℕ`! -/
theorem turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone
    {Φ Φ' : ℝ → ℝ}
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u)
    (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint_mom : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioi 0))
    (hint_der : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ n : ℕ, Tendsto (fun u : ℝ => u ^ (2 * n + 1) * Φ u) atTop (𝓝 0))
    (hmono : MonotoneOn (fun u : ℝ => -Φ' u / (u * Φ u)) (Set.Ioi 0)) (n : ℕ) :
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  dsimp only
  let b : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
  let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * b k
  let F : ℝ → ℝ := fun u => -Φ' u / (u * Φ u)
  have hcont_Φ : ContinuousOn Φ (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hderiv u hu).continuousAt
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k => setIntegral_Ioi_pow_pos hcont_Φ hpos (hint_mom k)
  have hγ_pos : ∀ k : ℕ, 0 < γ k := fun k => by
    dsimp only [γ]
    have h1 : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * k)
    exact mul_pos (div_pos h1 h2) (hb_pos k)
  -- Step 1: Integration by parts `(2k + 1) * b k = ∫_{u > 0} u^{2k + 2} F(u) Φ(u) du`
  have hibp : ∀ k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * b k =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k + 2) * F u * Φ u := by
    intro k
    have hG_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (2 * k + 1) * Φ t)
          (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * Φ u + u ^ (2 * k + 1) * Φ' u) u := fun u hu => by
      refine ((hasDerivAt_pow (2 * k + 1) u).mul (hderiv u hu)).congr_deriv ?_
      simp
    have hG_cont0 : ContinuousWithinAt (fun t : ℝ => t ^ (2 * k + 1) * Φ t) (Set.Ici 0) 0 :=
      (continuous_pow (2 * k + 1)).continuousWithinAt.mul hcont0
    have hterm1_int : IntegrableOn (fun u : ℝ => ((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * Φ u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hint_mom k).const_mul ((2 * k + 1 : ℕ) : ℝ))
        (fun u _ => by ring) measurableSet_Ioi
    have hG'_int : IntegrableOn
        (fun u : ℝ => ((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * Φ u + u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0) :=
      hterm1_int.add (hint_der k)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont0 hG_deriv hG'_int (htend k)
    rw [zero_pow (Nat.succ_ne_zero (2 * k)), zero_mul, sub_zero] at hftc
    have hsplit : (∫ u in Set.Ioi (0 : ℝ), ((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * Φ u + u ^ (2 * k + 1) * Φ' u) =
        ((2 * k + 1 : ℕ) : ℝ) * b k + ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k + 1) * Φ' u := by
      rw [integral_add hterm1_int (hint_der k)]
      congr 1; dsimp only [b]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    rw [hsplit] at hftc
    have hneg : ((2 * k + 1 : ℕ) : ℝ) * b k = ∫ u in Set.Ioi (0 : ℝ), -(u ^ (2 * k + 1) * Φ' u) := by
      rw [integral_neg]; linarith
    rw [hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hΦ0 : Φ u ≠ 0 := (hpos u hu).ne'
    dsimp only [F]
    rw [show u ^ (2 * k + 2) = u ^ (2 * k + 1) * u by rw [pow_succ]]
    field_simp [hu0, hΦ0]
  -- Step 2: 1D Chebyshev positivity at `u₀ = sqrt(b_{n+2} / b_{n+1})`
  let c : ℝ := b (n + 2) / b (n + 1)
  have hc_pos : 0 < c := div_pos (hb_pos (n + 2)) (hb_pos (n + 1))
  let u₀ : ℝ := Real.sqrt c
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr hc_pos
  have hu₀_sq : u₀ ^ 2 = c := Real.sq_sqrt hc_pos.le
  have hint_F1 : IntegrableOn (fun u : ℝ => u ^ (2 * n + 2) * F u * Φ u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_der n).neg (fun u hu => by
      have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have hΦ0 : Φ u ≠ 0 := (hpos u hu).ne'
      dsimp only [Pi.neg_apply, F]
      rw [show u ^ (2 * n + 2) = u ^ (2 * n + 1) * u by rw [pow_succ]]
      field_simp [hu0, hΦ0]) measurableSet_Ioi
  have hint_F2 : IntegrableOn (fun u : ℝ => u ^ (2 * (n + 1) + 2) * F u * Φ u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_der (n + 1)).neg (fun u hu => by
      have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have hΦ0 : Φ u ≠ 0 := (hpos u hu).ne'
      dsimp only [Pi.neg_apply, F]
      rw [show u ^ (2 * (n + 1) + 2) = u ^ (2 * (n + 1) + 1) * u by rw [pow_succ]]
      field_simp [hu0, hΦ0]) measurableSet_Ioi
  have hcheb_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ),
      (u ^ 2 - u₀ ^ 2) * (F u - F u₀) * (u ^ (2 * n + 2) * Φ u) := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hprod : 0 ≤ (u ^ 2 - u₀ ^ 2) * (F u - F u₀) := by
      rcases le_total u₀ u with hle | hle
      · exact mul_nonneg (by nlinarith) (sub_nonneg.mpr (hmono hu₀_pos hu hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (sub_nonpos.mpr (hmono hu hu₀_pos hle))
    exact mul_nonneg hprod (mul_nonneg (pow_nonneg hu_pos.le _) (hpos u hu).le)
  have hcheb_eval : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - u₀ ^ 2) * (F u - F u₀) * (u ^ (2 * n + 2) * Φ u)) =
      ((2 * (n + 1) + 1 : ℕ) : ℝ) * b (n + 1) - c * (((2 * n + 1 : ℕ) : ℝ) * b n) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (2 * (n + 1) + 2) * F u * Φ u -
        u₀ ^ 2 * (u ^ (2 * n + 2) * F u * Φ u)) (Set.Ioi 0) :=
      hint_F2.sub (hint_F1.const_mul (u₀ ^ 2))
    have h2 : IntegrableOn (fun u : ℝ => F u₀ * (u ^ (2 * (n + 2)) * Φ u) -
        (u₀ ^ 2 * F u₀) * (u ^ (2 * (n + 1)) * Φ u)) (Set.Ioi 0) :=
      ((hint_mom (n + 2)).const_mul (F u₀)).sub ((hint_mom (n + 1)).const_mul (u₀ ^ 2 * F u₀))
    have hcongr : Set.EqOn
        (fun u : ℝ => (u ^ 2 - u₀ ^ 2) * (F u - F u₀) * (u ^ (2 * n + 2) * Φ u))
        (fun u : ℝ => (u ^ (2 * (n + 1) + 2) * F u * Φ u - u₀ ^ 2 * (u ^ (2 * n + 2) * F u * Φ u)) -
          (F u₀ * (u ^ (2 * (n + 2)) * Φ u) - (u₀ ^ 2 * F u₀) * (u ^ (2 * (n + 1)) * Φ u)))
        (Set.Ioi 0) := fun u _ => by
      dsimp only
      have hp1 : u ^ (2 * (n + 1) + 2) = u ^ 2 * u ^ (2 * n + 2) := by rw [← pow_add]; congr 1; ring
      have hp2 : u ^ (2 * (n + 2)) = u ^ 2 * u ^ (2 * n + 2) := by rw [← pow_add]; congr 1; ring
      have hp3 : u ^ (2 * (n + 1)) = u ^ (2 * n + 2) := by congr 1
      rw [hp1, hp2, hp3]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub h1 h2,
      integral_sub hint_F2 (hint_F1.const_mul (u₀ ^ 2)),
      integral_sub ((hint_mom (n + 2)).const_mul (F u₀)) ((hint_mom (n + 1)).const_mul (u₀ ^ 2 * F u₀)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← hibp (n + 1), ← hibp n, hu₀_sq]
    have hzero : F u₀ * b (n + 2) - c * F u₀ * b (n + 1) = 0 := by
      dsimp only [c]; field_simp [(hb_pos (n + 1)).ne']; ring
    change (((2 * (n + 1) + 1 : ℕ) : ℝ) * b (n + 1) - c * (((2 * n + 1 : ℕ) : ℝ) * b n)) -
      (F u₀ * b (n + 2) - c * F u₀ * b (n + 1)) = _
    rw [hzero, sub_zero]
  have hb_turan : ((2 * n + 1 : ℕ) : ℝ) * b n * b (n + 2) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) * b (n + 1) ^ 2 := by
    have hge : c * (((2 * n + 1 : ℕ) : ℝ) * b n) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) * b (n + 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hge (hb_pos (n + 1)).le
    dsimp only [c] at hmul
    rw [mul_right_comm, div_mul_cancel₀ _ (hb_pos (n + 1)).ne'] at hmul
    linarith
  -- Step 3: Exact factorial cancellation `(2n + 1)/(2n + 3) * (b_n b_{n+2} / b_{n+1}^2) = γ_n γ_{n+2} / γ_{n+1}^2`
  have hγ_turan : γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 := by
    dsimp only [γ]
    have hf1 : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hf2 : (Nat.factorial (n + 2) : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf21 : (Nat.factorial (2 * (n + 1)) : ℝ) =
        ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * (Nat.factorial (2 * n) : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf22 : (Nat.factorial (2 * (n + 2)) : ℝ) =
        ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) *
          (Nat.factorial (2 * n) : ℝ) := by
      rw [show 2 * (n + 2) = (2 * n + 3) + 1 by ring, Nat.factorial_succ,
        show 2 * n + 3 = (2 * n + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hpos_f2n : (0 : ℝ) < (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * n)
    rw [hf1, hf2, hf21, hf22]
    have hcast1 : ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : ((2 * n + 4 : ℕ) : ℝ) = 2 * ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    have hcast3 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast3] at hb_turan
    have hdiff :
        (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) /
          (((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * (Nat.factorial (2 * n) : ℝ)) * b (n + 1)) ^ 2 -
        ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) * b n) *
          (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) /
            (((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) *
              (Nat.factorial (2 * n) : ℝ)) * b (n + 2)) =
        ((Nat.factorial n : ℝ) ^ 2 / (4 * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) ^ 2 *
          (Nat.factorial (2 * n) : ℝ) ^ 2)) *
          (((2 * n + 3 : ℕ) : ℝ) * b (n + 1) ^ 2 - ((2 * n + 1 : ℕ) : ℝ) * b n * b (n + 2)) := by
      rw [hcast1, hcast2]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2n3 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1, hn2, h2n1, h2n3, hpos_f2n.ne']
      ring
    have hnn : 0 ≤ ((Nat.factorial n : ℝ) ^ 2 / (4 * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) ^ 2 *
        (Nat.factorial (2 * n) : ℝ) ^ 2)) *
        (((2 * n + 3 : ℕ) : ℝ) * b (n + 1) ^ 2 - ((2 * n + 1 : ℕ) : ℝ) * b n * b (n + 2)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  exact ⟨hγ_pos n, hγ_turan, (jensenPoly_deg2_hyperbolic_iff_turan (hγ_pos (n + 2)).ne').mpr hγ_turan⟩

end

#print axioms xiPolyaJensenGamma_pos_and_raw_moments_logConvex
#print axioms turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone

end ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
