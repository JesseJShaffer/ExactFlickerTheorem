module

public import RiemannHypothesis.Research.ChasseSectorTheoremEngine
public import RiemannHypothesis.Research.WalshMatchedFactorsAndCoerciveWeilGlobalBridge
public import RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge
public import RiemannHypothesis.Research.ComplexCharPolyaGRHBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ChasseSectorAndQuarticWalshRestorationEngine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolyaKernelAndXiMomentsBridge HigherDegJensenHyperbolicityBridge
open PolarDerivAndSzegoEngine AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open LanglandsSelbergProductAndAdditivityBridge MaloSchurInterlacingAndHigherTuranRow0Engine
open WalshAdditiveConvolutionAndLanglandsRow0LiftEngine
open WalshMatchedFactorsAndCoerciveWeilGlobalBridge
open RealZeroJensenTransferEngine PhysicalThetaJensenEquivalenceBridge
open ComplexCharSelfDualAutocorrelationKernel ComplexCharPolyaGRHBridge
open RealThetaKernelAndAntiderivFTC CertifiedSiegelFixedPointEngine
open ChasseSectorTheoremEngine

@[expose] public section

/-!
# `GRH59b` (Part 2) — Arithmetic Sector Instantiation, `(D1)–(D4)` Walsh Restoration & `Q3-OBS`

1. **Chasse Arithmetic Instantiation (`GRH59b.1f`):** `Family` (`ξ`, `θ_2`, `L_χ4`), primitive
   complex Dirichlet characters `complexCharSelfDualGamma`, and quadratic Dedekind zeta
   `dedekindQuadJensenGamma` inherit all-shift sector hyperbolicity for `d * sin^2 δ ≤ 1`, `n ≥ 0`.
2. **Multi-Donor `(D1)–(D3)` & Conjugate–Conjugate Quartic `(D4)` (`GRH59b.2a`–`2b`):**
   - `(D1)` recurrence, `(D2)` scaling, `(D3)` limiting quadratic `(y + ∑ v_i⁻¹)^2 + β - ∑ v_i⁻²`.
   - `(D4)` operator & `walshAddConv` identities, ideal `β = 0, κ = 1` 4-distinct-root theorem
     for every `θ`, perturbative margin `-2 + (β + κ - 1) K^2 + β(κ - 1) < 0` (`Uniform_disk_proof.md` eq. 719),
     and Walsh additive convolution compatibility.
3. **`Q3-OBS` Obstructions (`GRH59b.3`):** Fixed off-line pair `β(d) = (d - 1) w - 1` violates Chasse
   (`d > 1 + 1/w`) and `(D4)` (`V > 2` everywhere, incl. `w = 1/100` at `d = 529, 1024`), and finite
   height `T` caps Chasse degree `D(T) ≤ ⌊1 / sin^2 δ(T)⌋ < ∞`.
-/

-- ============================================================================
-- SECTION 1: CHASSE SECTOR THEOREM ON `Family`, PRIMITIVE CHARS & DEDEKIND
-- ============================================================================

private lemma small_exponential_type_of_exp_kernel {K : ℝ → ℝ} {C₀ a c : ℝ}
    (hC₀ : 0 ≤ C₀) (_ha : 0 ≤ a) (hc : 0 < c)
    (hK : ∀ u : ℝ, 0 ≤ u → |K u| ≤ C₀ * Real.exp (a * u - c * Real.exp u))
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖∫ u in Set.Ioi (0 : ℝ), (K u : ℂ) * Complex.cosh (w * (u : ℂ))‖ ≤ C * Real.exp (η * ‖w‖ ^ 2) := by
  let b : ℝ := 1 / (4 * η); let U₀ : ℝ := (6 * (b + a + 1)) / (c / 2) + 1; let J : ℝ := b * U₀ ^ 2 + (a + 1) * U₀
  refine ⟨C₀ * Real.exp J, by positivity, fun w => ?_⟩
  have hmajor : ∀ u : ℝ, 0 ≤ u → a * u - c * Real.exp u + ‖w‖ * u ≤ J + η * ‖w‖ ^ 2 - u := fun u hu => by
    have hgauss : ‖w‖ * u ≤ η * ‖w‖ ^ 2 + b * u ^ 2 := by dsimp only [b]; field_simp [hη.ne']; nlinarith [sq_nonneg (2 * η * ‖w‖ - u)]
    have hcub : u ^ 3 / 6 ≤ Real.exp u := by simpa [Nat.factorial] using Real.pow_div_factorial_le_exp u hu 3
    have hpoly : b * u ^ 2 + (a + 1) * u - c * Real.exp u ≤ J := by
      by_cases hu0 : u ≤ U₀
      · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu0 2) (by dsimp [b]; positivity : 0 ≤ b)
        have h2 := mul_le_mul_of_nonneg_left hu0 (by linarith : 0 ≤ a + 1)
        linarith [mul_nonneg hc.le (Real.exp_pos u).le]
      · have hu_gt : U₀ < u := not_le.mp hu0
        have hpos : 0 ≤ 6 * (b + a + 1) / (c / 2) := by dsimp [b]; positivity
        have hu1 : 1 ≤ u := by dsimp [U₀] at hu_gt; linarith
        have hu2 : u ≤ u ^ 2 := by nlinarith
        have h4 : 6 * (b + a + 1) < (c / 2) * u := by
          linarith [(div_lt_iff₀ (half_pos hc)).mp (by dsimp [U₀] at hu_gt; linarith : 6 * (b + a + 1) / (c / 2) < u)]
        have h3_mul := mul_le_mul_of_nonneg_right h4.le (sq_nonneg u)
        have hcexp : (c / 6) * u ^ 3 ≤ c * Real.exp u := by linarith [mul_le_mul_of_nonneg_left hcub hc.le]
        have hba_nn : 0 ≤ b + a + 1 := by dsimp [b]; positivity
        have hquad : b * u ^ 2 + (a + 1) * u ≤ (b + a + 1) * u ^ 2 := by nlinarith
        have h2quad : 6 * (b + a + 1) * u ^ 2 ≤ 3 * (c * Real.exp u) := by
          linarith [show (c / 2) * u * u ^ 2 = 3 * ((c / 6) * u ^ 3) by ring]
        have hJ_nn : 0 ≤ J := by dsimp [J, b, U₀]; positivity
        linarith [mul_nonneg hba_nn (sq_nonneg u)]
    linarith
  have hpt : ∀ u : ℝ, 0 < u →
      ‖(K u : ℂ) * Complex.cosh (w * (u : ℂ))‖ ≤ C₀ * Real.exp J * Real.exp (η * ‖w‖ ^ 2) * Real.exp (-u) := fun u hu => by
    have hu0 : 0 ≤ u := hu.le
    have hnorm : ‖w * (u : ℂ)‖ = ‖w‖ * u := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    have hcosh : ‖Complex.cosh (w * (u : ℂ))‖ ≤ Real.exp (‖w‖ * u) := by
      rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have h1 := norm_add_le (Complex.exp (w * (u : ℂ))) (Complex.exp (-(w * (u : ℂ))))
      rw [Complex.norm_exp, Complex.norm_exp] at h1
      have h2 := Real.exp_le_exp.mpr ((Complex.re_le_norm (w * (u : ℂ))).trans hnorm.le)
      have h3 := Real.exp_le_exp.mpr ((Complex.re_le_norm (-(w * (u : ℂ)))).trans (by rw [norm_neg, hnorm]))
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |K u| * ‖Complex.cosh (w * (u : ℂ))‖ ≤ (C₀ * Real.exp (a * u - c * Real.exp u)) * Real.exp (‖w‖ * u) :=
          mul_le_mul (hK u hu0) hcosh (norm_nonneg _) (by positivity)
      _ = C₀ * Real.exp (a * u - c * Real.exp u + ‖w‖ * u) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ C₀ * Real.exp (J + η * ‖w‖ ^ 2 - u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hmajor u hu0)) hC₀
      _ = C₀ * Real.exp J * Real.exp (η * ‖w‖ ^ 2) * Real.exp (-u) := by simp only [sub_eq_add_neg, Real.exp_add]; ring
  have hnorm_le := MeasureTheory.norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul (C₀ * Real.exp J * Real.exp (η * ‖w‖ ^ 2)))
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => hpt u (Set.mem_Ioi.mp hu))
  rwa [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hnorm_le

private lemma jensenLimitFn_realSymm_local (γ : ℕ → ℝ) (z : ℂ) :
    jensenLimitFn γ (starRingEnd ℂ z) = starRingEnd ℂ (jensenLimitFn γ z) := by
  unfold jensenLimitFn
  by_cases hs : Summable (fun k : ℕ => ((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * z ^ k)
  · have hmap := (hs.hasSum.map (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq
    change _ = (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom _; rw [← hmap]; refine tsum_congr fun k => by simp
  · have hsc : ¬ Summable (fun k : ℕ => ((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * (starRingEnd ℂ z) ^ k) := fun h =>
      hs ((h.hasSum.map (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom Complex.continuous_conj).summable.congr fun k => by simp)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hsc, map_zero]

private lemma jensenLimitFn_zero_eq (γ : ℕ → ℝ) : jensenLimitFn γ 0 = (γ 0 : ℂ) := by
  unfold jensenLimitFn; rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]; simp

/-- **`GRH59b.1f` (Chasse's Sector Theorem for `Family`, Primitive Characters & Dedekind Zeta):** -/
theorem chasse_family_primitiveChar_and_dedekind_sectors :
    (∀ {δ : ℝ}, 0 ≤ δ → δ < Real.pi / 2 → ∀ {γ : ℕ → ℝ}, (∀ k, γ k ≠ 0) →
      (∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |γ k| * R ^ k / (Nat.factorial k : ℝ))) →
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖jensenLimitFn γ z‖ ≤ C * Real.exp (η * ‖z‖)) →
      (∀ z : ℂ, jensenLimitFn γ z = 0 → z ∈ closedLeftSector (Real.tan δ)) →
      ∀ d n : ℕ, 1 ≤ d → (d : ℝ) * Real.sin δ ^ 2 ≤ 1 → IsHyperbolicRealPoly (jensenPoly γ d n)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ < Real.pi / 2 → ∀ (f : Family),
      (∀ z : ℂ, jensenLimitFn f.gamma z = 0 → z ∈ closedLeftSector (Real.tan δ)) →
      ∀ d n : ℕ, 1 ≤ d → (d : ℝ) * Real.sin δ ^ 2 ≤ 1 → IsHyperbolicRealPoly (jensenPoly f.gamma d n)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ < Real.pi / 2 → ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (∀ k, complexCharSelfDualGamma q χ k ≠ 0) →
      (∀ z : ℂ, jensenLimitFn (complexCharSelfDualGamma q χ) z = 0 → z ∈ closedLeftSector (Real.tan δ)) →
      ∀ d n : ℕ, 1 ≤ d → (d : ℝ) * Real.sin δ ^ 2 ≤ 1 → IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma q χ) d n)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ < Real.pi / 2 → ∀ {D : ℕ} [NeZero D], 2 ≤ D →
      ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}, CertifiedNoSiegelZero D χ χZ →
      (∀ k, dedekindQuadJensenGamma D χZ (if χ.Even then .even0 else .odd1) k ≠ 0) →
      (∀ z : ℂ, jensenLimitFn xiPolyaJensenGamma z = 0 → z ∈ closedLeftSector (Real.tan δ)) →
      (∀ z : ℂ, jensenLimitFn (charPolyaJensenGamma D χZ (if χ.Even then .even0 else .odd1)) z = 0 → z ∈ closedLeftSector (Real.tan δ)) →
      ∀ d n : ℕ, 1 ≤ d → (d : ℝ) * Real.sin δ ^ 2 ≤ 1 →
        IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ (if χ.Even then .even0 else .odd1)) d n)) := by
  have hmain : ∀ {δ : ℝ}, 0 ≤ δ → δ < Real.pi / 2 → ∀ {γ : ℕ → ℝ}, (∀ k, γ k ≠ 0) →
      (∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |γ k| * R ^ k / (Nat.factorial k : ℝ))) →
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖jensenLimitFn γ z‖ ≤ C * Real.exp (η * ‖z‖)) →
      (∀ z : ℂ, jensenLimitFn γ z = 0 → z ∈ closedLeftSector (Real.tan δ)) →
      ∀ d n : ℕ, 1 ≤ d → (d : ℝ) * Real.sin δ ^ 2 ≤ 1 → IsHyperbolicRealPoly (jensenPoly γ d n) := by
    intro δ hδ0 hδ1 γ hγ hsum hgrowth hzeros d n hd hsin
    have hτ : 0 ≤ Real.tan δ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hδ0 hδ1.le
    let c : ℝ := γ 0; have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hγ 0)
    let G : ℂ → ℂ := fun z => jensenLimitFn γ z / (c : ℂ)
    have hdiff := (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hsum).1
    obtain ⟨P, hP0, hPsec, hPlim⟩ := exists_sector_polynomial_limit hτ (hdiff.div_const (c : ℂ))
      (by dsimp only [G, c]; rw [jensenLimitFn_zero_eq, div_self (Complex.ofReal_ne_zero.mpr (hγ 0))])
      (fun z => by rw [jensenLimitFn_realSymm_local, map_div₀, Complex.conj_ofReal])
      (fun z hz => hzeros z ((div_eq_zero_iff.mp hz).resolve_right hcC)) (by
      intro ε hε; obtain ⟨K, hK, hbd⟩ := hgrowth (ε / 4) (by positivity)
      let R : ℝ := 2 + 2 * (K / |c|) / ε; have hKc : 0 ≤ K / |c| := div_nonneg hK (abs_nonneg c)
      refine ⟨R, by dsimp [R]; linarith [div_nonneg (show 0 ≤ 2 * (K / |c|) by positivity) hε.le], fun z hz => ?_⟩
      have hn : ‖z‖ = 2 * R := mem_sphere_zero_iff_norm.mp hz
      have hcoef : K / |c| ≤ Real.exp (ε * R / 2) := (by dsimp [R]; field_simp [hε.ne']; nlinarith : K / |c| ≤ ε * R / 2 + 1).trans (Real.add_one_le_exp _)
      change ‖jensenLimitFn γ z / (c : ℂ)‖ ≤ _; rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      calc ‖jensenLimitFn γ z‖ / |c| ≤ (K * Real.exp (ε / 4 * ‖z‖)) / |c| := div_le_div_of_nonneg_right (hbd z) (abs_nonneg c)
        _ = (K / |c|) * Real.exp (ε * R / 2) := by rw [hn, show ε / 4 * (2 * R) = ε * R / 2 by ring]; ring
        _ ≤ Real.exp (ε * R / 2) * Real.exp (ε * R / 2) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring)
    have hh := ((uniformContinuous_const_smul (c : ℂ)).comp_tendstoUniformlyOn hPlim).tendstoLocallyUniformlyOn
    have hPmul : (fun k (z : ℂ) => Polynomial.aeval z (Polynomial.C c * P k)) = (fun k (z : ℂ) => (c : ℂ) • Polynomial.aeval z (P k)) := by
      ext k z; simp [smul_eq_mul]
    have hGeq : (fun z : ℂ => (c : ℂ) • G z) = jensenLimitFn γ := by
      ext z; dsimp only [G]; rw [smul_eq_mul, mul_div_cancel₀ _ hcC]
    refine chasse_entire_limit_sector_all_shifts hδ0 hδ1 hγ (by simpa using hsum 1 one_pos) (fun k => Polynomial.C c * P k)
      (fun k => by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero, hP0 k, mul_one]; exact hγ 0)
      (fun k z hz => by rw [map_mul, Polynomial.aeval_C] at hz; exact hPsec k z ((mul_eq_zero.mp hz).resolve_left hcC))
      ?_ d n hd hsin
    rw [hPmul, ← hGeq]; exact hh
  refine ⟨hmain, fun h0 h1 f => hmain h0 h1 (fun k => (f.positive k).ne') (family_integral_and_summability f).2 (family_small_exponential_type f), ?_, ?_⟩
  · intro δ hδ0 hδ1 q _ hq2 χ hprim hγ hzeros d n hd hsin
    have hbr := generalCharAbsorber_mul_inv_eq_selfDual_polya_and_gamma hq2 hprim
    obtain ⟨_, _, _, C₀, hC₀, hbd⟩ := complexCharSelfDualKernel_eq_conv_and_even hq2 hprim
    refine hmain hδ0 hδ1 hγ hbr.2.2 (fun η hη => ?_) hzeros d n hd hsin
    obtain ⟨C, hC, hCbd⟩ := small_exponential_type_of_exp_kernel hC₀ (by norm_num) (div_pos Real.pi_pos (Nat.cast_pos.mpr (by lia))) hbd η hη
    refine ⟨C, hC, fun z => ?_⟩; obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2); rw [← hbr.2.1 w, hbr.1 w, norm_pow]; exact hCbd w
  · intro δ hδ0 hδ1 D _ hD2 χ χZ hcert hγ hxi_z hch_z d n hd hsin
    let ε := if χ.Even then CharParity.even0 else CharParity.odd1
    have hbr := dedekindQuad_polya_bridge_and_jensen_rh_grh hD2 hcert
    have hch := completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD2 hcert.2.2.2.1 ε rfl
    have hxi_ser : ∀ z : ℂ, completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) = jensenLimitFn xiPolyaJensenGamma (z ^ 2) := fun z => by
      unfold jensenLimitFn; rw [← (completedXiAbsorber_eq_polyaIntegral_and_gamma_series z).2.tsum_eq]; exact tsum_congr fun k => by rw [pow_mul]
    have hch_growth : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖jensenLimitFn (charPolyaJensenGamma D χZ ε) z‖ ≤ C * Real.exp (η * ‖z‖) := fun η hη => by
      let K := 2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2
      have hK_bd : ∀ u : ℝ, 0 ≤ u → |charPolyaKernel D χZ ε u| ≤ (2 * K) * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (D : ℝ)) * Real.exp u) := fun u hu => by
        have ht := (realParityTheta_continuousOn_and_exp_bound (by lia : 1 ≤ D) (isRealCharLift_props hD2 hcert.2.2.2.1).2.2.1 ε).2 (Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * u))
        have hα : (match ε with | .even0 => (1 / 2 : ℝ) | .odd1 => 3 / 2) ≤ 3 / 2 := by cases ε <;> norm_num
        simp only [charPolyaKernel, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [show (2 * K) * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (D : ℝ)) * Real.exp u) =
            2 * (K * Real.exp (-(Real.pi / (D : ℝ)) * Real.exp u)) * Real.exp ((3 / 2 : ℝ) * u) by
          rw [show (3 / 2 : ℝ) * u - (Real.pi / (D : ℝ)) * Real.exp u = -(Real.pi / (D : ℝ)) * Real.exp u + (3 / 2 : ℝ) * u by ring, Real.exp_add]; ring]
        have hexp_u : Real.exp u ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
        have hcoef_pos : 0 < Real.pi / (D : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr (by lia : 0 < D))
        have he2 : Real.exp (-Real.pi * Real.exp (2 * u) / (D : ℝ)) ≤ Real.exp (-(Real.pi / (D : ℝ)) * Real.exp u) :=
          Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hexp_u hcoef_pos.le; linarith [show -Real.pi * Real.exp (2 * u) / (D : ℝ) = -(Real.pi / (D : ℝ)) * Real.exp (2 * u) by ring])
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left he2 (by positivity))) (by norm_num))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hu)) (Real.exp_pos _).le (by dsimp [K]; positivity)
      obtain ⟨C, hC, hCbd⟩ := small_exponential_type_of_exp_kernel (by dsimp [K]; positivity) (by norm_num) (div_pos Real.pi_pos (Nat.cast_pos.mpr (by lia))) hK_bd η hη
      refine ⟨C, hC, fun z => ?_⟩; obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2); rw [← hch.2.1 w, hch.1 w, norm_pow]; exact hCbd w
    refine hmain hδ0 hδ1 hγ hbr.2.1 (fun η hη => ?_) (fun z hz => ?_) d n hd hsin
    · obtain ⟨C₁, hC₁, h1⟩ := family_small_exponential_type .xi (η / 2) (half_pos hη); obtain ⟨C₂, hC₂, h2⟩ := hch_growth (η / 2) (half_pos hη)
      refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun z => ?_⟩; obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2); rw [← hbr.1 w, hxi_ser w, hch.2.1 w, norm_mul]
      calc ‖jensenLimitFn xiPolyaJensenGamma (w ^ 2)‖ * ‖jensenLimitFn (charPolyaJensenGamma D χZ ε) (w ^ 2)‖
          ≤ (C₁ * Real.exp (η / 2 * ‖w ^ 2‖)) * (C₂ * Real.exp (η / 2 * ‖w ^ 2‖)) := mul_le_mul (h1 (w ^ 2)) (h2 (w ^ 2)) (norm_nonneg _) (by positivity)
        _ = C₁ * C₂ * Real.exp (η * ‖w ^ 2‖) := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    · obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2); rw [← hbr.1 w, hxi_ser w, hch.2.1 w, mul_eq_zero] at hz
      rcases hz with h1 | h2; exact hxi_z (w ^ 2) h1; exact hch_z (w ^ 2) h2

-- ============================================================================
-- SECTION 2: MULTI-DONOR `(D1)–(D3)` & CONJUGATE–CONJUGATE QUARTIC `(D4)`
-- ============================================================================

noncomputable def d1RecurrenceRev (d : ℕ) (B : ℝ) : List ℝ → Polynomial ℝ
  | [] => Polynomial.X ^ 2 + Polynomial.C B
  | c :: rest =>
    let prev := d1RecurrenceRev d B rest
    (Polynomial.X - Polynomial.C (d : ℝ)) * Polynomial.derivative prev +
      (Polynomial.C c * (Polynomial.X - Polynomial.C (d : ℝ)) + Polynomial.C (((d : ℝ) - 2 - (rest.length : ℝ)))) * prev

/-- `(D1)` polynomial recurrence starting from `R_0(X) = X^2 + B`. -/
noncomputable def d1Recurrence (d : ℕ) (B : ℝ) (cs : List ℝ) : Polynomial ℝ := d1RecurrenceRev d B cs.reverse

/-- Iterated `(c + ∂_X)` operator on `ℝ[X]`. -/
noncomputable def iterDiffAddOp : List ℝ → Polynomial ℝ → Polynomial ℝ
  | [], P => P
  | c :: rest, P => iterDiffAddOp rest (Polynomial.derivative P + Polynomial.C c * P)

noncomputable def d2RecurrenceRev (d : ℕ) (h B : ℝ) : List ℝ → Polynomial ℝ
  | [] => Polynomial.X ^ 2 + Polynomial.C (B / h ^ 2)
  | v :: rest =>
    let prev := d2RecurrenceRev d h B rest; let δ : ℝ := h / (d : ℝ); let η : ℝ := h ^ 2 / (d : ℝ)
    (1 - Polynomial.C δ * Polynomial.X) * Polynomial.derivative prev +
      (Polynomial.C (v + ((rest.length + 2 : ℕ) : ℝ) * δ) - Polynomial.C (η + v * δ) * Polynomial.X) * prev

/-- `(D2)` scaled recurrence `f_{j+1} = (1 - δ Y) f_j' + (v_{j+1} + (j+2) δ - (η + v_{j+1} δ) Y) f_j`. -/
noncomputable def d2Recurrence (d : ℕ) (h B : ℝ) (vs : List ℝ) : Polynomial ℝ := d2RecurrenceRev d h B vs.reverse

/-- Limiting multi-donor operator `∏ (1 + v_i⁻¹ ∂_y)`. -/
noncomputable def multiDonorLimitOp : List ℝ → Polynomial ℝ → Polynomial ℝ
  | [], P => P
  | vi :: rest, P => multiDonorLimitOp rest (P + Polynomial.C vi * Polynomial.derivative P)

/-- Exact `(D3)` limiting quadratic `(y + ∑ v_i⁻¹)^2 + β - ∑ v_i⁻²`. -/
noncomputable def multiDonorLimitQuad (vinvs : List ℝ) (β : ℝ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C vinvs.sum) ^ 2 + Polynomial.C (β - (vinvs.map (· ^ 2)).sum)

private lemma iterDiffAddOp_snoc (cs : List ℝ) (c : ℝ) (P : Polynomial ℝ) :
    iterDiffAddOp (cs ++ [c]) P = Polynomial.derivative (iterDiffAddOp cs P) + Polynomial.C c * iterDiffAddOp cs P := by
  induction cs generalizing P with | nil => rfl | cons a rest ih => simp [iterDiffAddOp, ih]

private lemma d1Recurrence_snoc (d : ℕ) (B : ℝ) (cs : List ℝ) (c : ℝ) :
    d1Recurrence d B (cs ++ [c]) =
      (Polynomial.X - Polynomial.C (d : ℝ)) * Polynomial.derivative (d1Recurrence d B cs) +
        (Polynomial.C c * (Polynomial.X - Polynomial.C (d : ℝ)) + Polynomial.C (((d : ℝ) - 2 - (cs.length : ℝ)))) * d1Recurrence d B cs := by
  simp [d1Recurrence, List.reverse_append, d1RecurrenceRev, List.length_reverse]

private lemma d2Recurrence_snoc (d : ℕ) (h B : ℝ) (vs : List ℝ) (v : ℝ) :
    d2Recurrence d h B (vs ++ [v]) =
      (1 - Polynomial.C (h / (d : ℝ)) * Polynomial.X) * Polynomial.derivative (d2Recurrence d h B vs) +
        (Polynomial.C (v + ((vs.length + 2 : ℕ) : ℝ) * (h / (d : ℝ))) -
          Polynomial.C (h ^ 2 / (d : ℝ) + v * (h / (d : ℝ))) * Polynomial.X) * d2Recurrence d h B vs := by
  simp [d2Recurrence, List.reverse_append, d2RecurrenceRev, List.length_reverse]

/-- **`GRH59b.2a` (Multi-Donor `(D1)–(D3)` Recurrences, Scaling & Two-Real-Root Restoration):** -/
theorem multiDonor_D1_D2_D3_walsh_restoration :
    (∀ (d : ℕ) (B : ℝ) (cs : List ℝ), cs.length + 2 ≤ d →
      iterDiffAddOp cs (conjBlockSym d B) = Polynomial.X ^ (d - 2 - cs.length) * (d1Recurrence d B cs).comp (Polynomial.X + Polynomial.C (d : ℝ))) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ {h : ℝ}, h ≠ 0 → ∀ (B : ℝ) (vs : List ℝ),
      (d1Recurrence d B (vs.map (fun v => 1 + v / h))).comp (Polynomial.C h * Polynomial.X) =
        Polynomial.C (h ^ 2 * (-((d : ℝ) / h)) ^ vs.length) * d2Recurrence d h B vs) ∧
    (∀ (vinvs : List ℝ) (β : ℝ), multiDonorLimitOp vinvs (Polynomial.X ^ 2 + Polynomial.C β) = multiDonorLimitQuad vinvs β) ∧
    (∀ (vinvs : List ℝ) (β : ℝ), β < (vinvs.map (· ^ 2)).sum →
      IsHyperbolicRealPoly (multiDonorLimitQuad vinvs β) ∧
      ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ multiDonorLimitQuad vinvs β = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d B cs hlen; induction cs using List.reverseRecOn with
    | nil => simp [iterDiffAddOp, d1Recurrence, d1RecurrenceRev, conjBlockSym, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp]
    | append_singleton cs c ih =>
      have hlen' : cs.length + 2 ≤ d := by simp only [List.length_append, List.length_singleton] at hlen; lia
      have hpow : d - 2 - cs.length = (d - 2 - (cs ++ [c]).length) + 1 := by
        simp only [List.length_append, List.length_singleton] at hlen ⊢
        rw [Nat.sub_sub, Nat.sub_sub]; lia
      rw [iterDiffAddOp_snoc, ih hlen', d1Recurrence_snoc, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      have hcomp_der : Polynomial.derivative ((d1Recurrence d B cs).comp (Polynomial.X + Polynomial.C (d : ℝ))) =
          (Polynomial.derivative (d1Recurrence d B cs)).comp (Polynomial.X + Polynomial.C (d : ℝ)) := by
        rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]
      have hcast : ((d - 2 - cs.length : ℕ) : ℝ) = (d : ℝ) - 2 - (cs.length : ℝ) := by
        have hlen_nat : 2 + cs.length ≤ d := by simp only [List.length_append, List.length_singleton] at hlen; lia
        rw [Nat.cast_sub (by lia), Nat.cast_sub (by lia)]; norm_num
      rw [hcomp_der, show d - 2 - cs.length - 1 = d - 2 - (cs ++ [c]).length by
        simp only [List.length_append, List.length_singleton]; rw [Nat.sub_sub]]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [hcast]
      conv_lhs => rw [hpow, pow_succ]
      ring
  · intro d hd h hh B vs; have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    induction vs using List.reverseRecOn with
    | nil =>
      simp only [List.reverse_nil, List.map_nil, List.length_nil, d1Recurrence, d2Recurrence, d1RecurrenceRev,
        d2RecurrenceRev, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp]
      refine Polynomial.funext fun y => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, pow_zero]
      field_simp [hh]
    | append_singleton vs v ih =>
      rw [List.map_append, List.map_singleton, d1Recurrence_snoc, d2Recurrence_snoc, List.length_append, List.length_singleton, List.length_map]
      have hder_comp : (Polynomial.derivative (d1Recurrence d B (vs.map (fun v => 1 + v / h)))).comp (Polynomial.C h * Polynomial.X) =
          Polynomial.C h⁻¹ * Polynomial.derivative ((d1Recurrence d B (vs.map (fun v => 1 + v / h))).comp (Polynomial.C h * Polynomial.X)) := by
        rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hh, Polynomial.C_1, one_mul]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [hder_comp, ih, Polynomial.derivative_C_mul]; refine Polynomial.funext fun y => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, pow_succ]
      push_cast; field_simp [hh, hd_ne]; ring
  · intro vinvs β
    have hgen : ∀ (l : List ℝ) (μ γ : ℝ), multiDonorLimitOp l ((Polynomial.X + Polynomial.C μ) ^ 2 + Polynomial.C γ) =
        (Polynomial.X + Polynomial.C (μ + l.sum)) ^ 2 + Polynomial.C (γ - (l.map (· ^ 2)).sum) := fun l => by
      induction l with | nil => intro μ γ; simp [multiDonorLimitOp] | cons vi rest ih =>
        intro μ γ; simp only [multiDonorLimitOp, List.sum_cons, List.map_cons]
        have hder : Polynomial.derivative ((Polynomial.X + Polynomial.C μ) ^ 2 + Polynomial.C γ) = Polynomial.C 2 * (Polynomial.X + Polynomial.C μ) := by
          rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]; simp [Polynomial.C_ofNat]
        have hid : (Polynomial.X + Polynomial.C μ) ^ 2 + Polynomial.C γ + Polynomial.C vi * (Polynomial.C 2 * (Polynomial.X + Polynomial.C μ)) =
            (Polynomial.X + Polynomial.C (μ + vi)) ^ 2 + Polynomial.C (γ - vi ^ 2) := Polynomial.funext fun y => by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
        rw [hder, hid, ih, add_assoc, sub_sub]
    simpa [multiDonorLimitQuad] using hgen vinvs 0 β
  · intro vinvs β hlt; let s : ℝ := Real.sqrt ((vinvs.map (· ^ 2)).sum - β)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hlt); have hs2 : s ^ 2 = (vinvs.map (· ^ 2)).sum - β := Real.sq_sqrt (sub_pos.mpr hlt).le
    let r₁ : ℝ := -vinvs.sum - s; let r₂ : ℝ := -vinvs.sum + s
    have heq : multiDonorLimitQuad vinvs β = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := Polynomial.funext fun y => by
      dsimp only [multiDonorLimitQuad, r₁, r₂]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      have hid : (y + vinvs.sum) ^ 2 + (β - (vinvs.map (· ^ 2)).sum) - (y - (-vinvs.sum - s)) * (y - (-vinvs.sum + s)) = s ^ 2 - ((vinvs.map (· ^ 2)).sum - β) := by ring
      rw [← sub_eq_zero, hid, hs2, sub_self]
    refine ⟨fun z hz => ?_, r₁, r₂, by dsimp [r₁, r₂]; linarith, heq⟩
    have hzr : ∀ r : ℝ, Polynomial.aeval z (Polynomial.X - Polynomial.C r) = z - (r : ℂ) := fun r => by simp
    rw [heq, map_mul, hzr, hzr] at hz
    rcases mul_eq_zero.mp hz with h1 | h2 <;> [rw [sub_eq_zero.mp h1, Complex.ofReal_im]; rw [sub_eq_zero.mp h2, Complex.ofReal_im]]

/-- Exact `(D4)` scaled quartic `V(y)` (`Uniform_disk_proof.md` eq. `(D4)`). -/
noncomputable def d4QuarticV (d : ℕ) (L β c w2 : ℝ) : Polynomial ℝ :=
  let S : Polynomial ℝ := 1 - Polynomial.C (1 / L) * Polynomial.X
  let l1 : Polynomial ℝ := Polynomial.C ((c - 1) * L + 2 / L) - Polynomial.C c * Polynomial.X
  let l2 : Polynomial ℝ := Polynomial.C ((c - 1) * L + 3 / L) - Polynomial.C c * Polynomial.X
  Polynomial.C (2 * (1 + w2)) * S ^ 2 +
    Polynomial.C 2 * Polynomial.X * S * (l1 + l2 - Polynomial.C (1 / L) + Polynomial.C (w2 * (-2 * L + 4 / L))) +
    (Polynomial.X ^ 2 + Polynomial.C β) * (l1 * l2 - Polynomial.C c * S + Polynomial.C (w2 * ((d : ℝ) - 5 + 6 / (d : ℝ))))

/-- Unfactored `(D4)` differential operator `(1 + w2) G'' + 2 c G' + c^2 G` on `G = conjBlockSym d (d * β)`. -/
noncomputable def d4UnfactoredOp (d : ℕ) (β c w2 : ℝ) : Polynomial ℝ :=
  let G := conjBlockSym d ((d : ℝ) * β)
  Polynomial.C (1 + w2) * Polynomial.derivative (Polynomial.derivative G) + Polynomial.C (2 * c) * Polynomial.derivative G + Polynomial.C (c ^ 2) * G

/-- Second conjugate-block reciprocal symbol for Walsh additive convolution in `(D4)`. -/
noncomputable def d4SecondBlock (d : ℕ) (c w2 : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ d + Polynomial.C (2 * (d : ℝ) * c⁻¹) * Polynomial.X ^ (d - 1) + Polynomial.C ((d : ℝ) * ((d : ℝ) - 1) * (1 + w2) * c⁻¹ ^ 2) * Polynomial.X ^ (d - 2)

/-- Ideal `(D4)` comparison quartic `V_0(y) = (y^2 + β)((y - θ)^2 + κ - 1) - 4 y (y - θ) + 2`. -/
noncomputable def d4IdealQuartic (β κ θ : ℝ) : Polynomial ℝ :=
  (Polynomial.X ^ 2 + Polynomial.C β) * ((Polynomial.X - Polynomial.C θ) ^ 2 + Polynomial.C (κ - 1)) - Polynomial.C 4 * Polynomial.X * (Polynomial.X - Polynomial.C θ) + Polynomial.C 2

private lemma d4UnfactoredOp_comp_eq {d : ℕ} (hd : 4 ≤ d) {L : ℝ} (hL : L ≠ 0) (hL2 : L ^ 2 = (d : ℝ)) (β c w2 : ℝ) :
    (d4UnfactoredOp d β c w2).comp (-Polynomial.C (d : ℝ) + Polynomial.C L * Polynomial.X) =
      Polynomial.C ((d : ℝ) ^ 2) * (-Polynomial.C (d : ℝ) + Polynomial.C L * Polynomial.X) ^ (d - 4) * d4QuarticV d L β c w2 := by
  set G := conjBlockSym d ((d : ℝ) * β); set Q : ℝ[X] := (Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C ((d : ℝ) * β)
  have hQp : Polynomial.derivative Q = Polynomial.C 2 * (Polynomial.X + Polynomial.C (d : ℝ)) := by
    dsimp only [Q]; rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]; simp [Polynomial.C_ofNat]
  have hQpp : Polynomial.derivative (Polynomial.derivative Q) = Polynomial.C 2 := by
    rw [hQp, Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
  have hGp : Polynomial.derivative G = Polynomial.X ^ (d - 3) * (Polynomial.C ((d - 2 : ℕ) : ℝ) * Q + Polynomial.X * Polynomial.derivative Q) := by
    dsimp only [G, conjBlockSym]; change Polynomial.derivative (Polynomial.X ^ (d - 2) * Q) = _
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, show d - 2 - 1 = d - 3 by lia, show d - 2 = (d - 3) + 1 by lia, pow_succ]; simp only [Polynomial.C_eq_natCast]; ring
  have hGpp : Polynomial.derivative (Polynomial.derivative G) = Polynomial.X ^ (d - 4) *
      (Polynomial.C (((d - 2 : ℕ) : ℝ) * ((d - 3 : ℕ) : ℝ)) * Q + Polynomial.C (2 * ((d - 2 : ℕ) : ℝ)) * Polynomial.X * Polynomial.derivative Q + Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative Q)) := by
    have hsub : Polynomial.derivative (Polynomial.C ((d - 2 : ℕ) : ℝ) * Q + Polynomial.X * Polynomial.derivative Q) =
        Polynomial.C ((d - 2 : ℕ) : ℝ) * Polynomial.derivative Q + (Polynomial.derivative Q + Polynomial.X * Polynomial.derivative (Polynomial.derivative Q)) := by
      rw [Polynomial.derivative_add (f := Polynomial.C ((d - 2 : ℕ) : ℝ) * Q),
        Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    rw [hGp, Polynomial.derivative_mul, Polynomial.derivative_X_pow, hsub,
      show d - 3 - 1 = d - 4 by lia, show d - 3 = (d - 4) + 1 by lia, pow_succ]
    simp only [Polynomial.C_eq_natCast, Polynomial.C_mul, Polynomial.C_ofNat]
    push_cast; rw [Nat.cast_sub (by lia : 2 ≤ d), Nat.cast_sub (by lia : 4 ≤ d)]; ring
  have hOp_fac : d4UnfactoredOp d β c w2 = Polynomial.X ^ (d - 4) *
      (Polynomial.C (1 + w2) * (Polynomial.C (((d - 2 : ℕ) : ℝ) * ((d - 3 : ℕ) : ℝ)) * Q +
        Polynomial.C (2 * ((d - 2 : ℕ) : ℝ)) * Polynomial.X * Polynomial.derivative Q + Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative Q)) +
       Polynomial.C (2 * c) * (Polynomial.C ((d - 2 : ℕ) : ℝ) * Polynomial.X * Q + Polynomial.X ^ 2 * Polynomial.derivative Q) +
       Polynomial.C (c ^ 2) * (Polynomial.X ^ 2 * Q)) := by
    have hG_eq : G = Polynomial.X ^ (d - 4) * (Polynomial.X ^ 2 * Q) := by dsimp only [G, conjBlockSym]; change Polynomial.X ^ (d - 2) * Q = _; rw [show d - 2 = (d - 4) + 2 by lia, pow_add]; ring
    have hGp_eq : Polynomial.derivative G = Polynomial.X ^ (d - 4) * (Polynomial.C ((d - 2 : ℕ) : ℝ) * Polynomial.X * Q + Polynomial.X ^ 2 * Polynomial.derivative Q) := by
      rw [hGp, show d - 3 = (d - 4) + 1 by lia, pow_succ]; ring
    unfold d4UnfactoredOp; change Polynomial.C (1 + w2) * Polynomial.derivative (Polynomial.derivative G) + Polynomial.C (2 * c) * Polynomial.derivative G + Polynomial.C (c ^ 2) * G = _
    rw [hGpp, hGp_eq, hG_eq]; ring
  rw [hOp_fac, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hlin : Polynomial.C ((d : ℝ) ^ 2) * (-Polynomial.C (d : ℝ) + Polynomial.C L * Polynomial.X) ^ (d - 4) * d4QuarticV d L β c w2 =
      (-Polynomial.C (d : ℝ) + Polynomial.C L * Polynomial.X) ^ (d - 4) * (Polynomial.C ((d : ℝ) ^ 2) * d4QuarticV d L β c w2) := by ring
  rw [hlin]; congr 1
  rw [hQpp, hQp, show ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 by rw [Nat.cast_sub (by lia)]; norm_num, show ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 by rw [Nat.cast_sub (by lia)]; norm_num]
  refine Polynomial.funext fun y => ?_; dsimp only [Q, d4QuarticV]
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg]
  rw [show (d : ℝ) = L ^ 2 from hL2.symm]; field_simp [hL]; ring

private lemma walshAddConv_d4SecondBlock_eq {d : ℕ} (hd : 2 ≤ d) (G : ℝ[X]) {c : ℝ} (hc : c ≠ 0) (w2 : ℝ) :
    walshAddConv d G (d4SecondBlock d c w2) = Polynomial.C (c⁻¹ ^ 2) *
      (Polynomial.C (1 + w2) * Polynomial.derivative (Polynomial.derivative G) + Polynomial.C (2 * c) * Polynomial.derivative G + Polynomial.C (c ^ 2) * G) := by
  have hd1_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))
  have hd2_ne : (Nat.factorial (d - 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 2))
  have hfac1 : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    conv_lhs => rw [show d = (d - 1) + 1 by lia, Nat.factorial_succ]
    push_cast; rw [show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by rw [Nat.cast_sub (by lia)]; ring]
  have hfac1_sub : (Nat.factorial (d - 1) : ℝ) = ((d : ℝ) - 1) * (Nat.factorial (d - 2) : ℝ) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by lia, Nat.factorial_succ]
    push_cast; rw [show ((d - 2 : ℕ) : ℝ) + 1 = (d : ℝ) - 1 by rw [Nat.cast_sub (by lia)]; ring]
  ext k; rw [walshAddConv_coeff, Polynomial.coeff_C_mul]
  have hQ_coeff : ∀ j : ℕ, (d4SecondBlock d c w2).coeff j = (if j = d then 1 else 0) + (if j = d - 1 then 2 * (d : ℝ) * c⁻¹ else 0) +
      (if j = d - 2 then (d : ℝ) * ((d : ℝ) - 1) * (1 + w2) * c⁻¹ ^ 2 else 0) := fun j => by
    unfold d4SecondBlock; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h1 : j = d <;> by_cases h2 : j = d - 1 <;> by_cases h3 : j = d - 2 <;> simp [h1, h2, h3]
  have hsplit : Finset.range (d + 1) = {d, d - 1, d - 2} ∪ (Finset.range (d + 1) \ {d, d - 1, d - 2}) := by
    ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    exact ⟨fun hj => if h : j = d ∨ j = d - 1 ∨ j = d - 2 then Or.inl h else Or.inr ⟨hj, h⟩,
      fun hj => by rcases hj with (rfl | rfl | rfl) | ⟨hj, _⟩ <;> lia⟩
  have hrest : ∑ j ∈ Finset.range (d + 1) \ {d, d - 1, d - 2},
      (d4SecondBlock d c w2).coeff j * (Nat.factorial j : ℝ) *
        ((Nat.factorial (d - j + k) : ℝ) / (Nat.factorial k : ℝ)) * G.coeff (d - j + k) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hQ_coeff]; simp [hnot.1, hnot.2.1, hnot.2.2]
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, hrest, add_zero]
  have hne1 : d ≠ d - 1 := by lia
  have hne2 : d ≠ d - 2 := by lia
  have hne12 : d - 1 ≠ d - 2 := by lia
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, hQ_coeff d, hQ_coeff (d - 1), hQ_coeff (d - 2)]
  simp only [↓reduceIte, hne1, hne2, hne1.symm, hne2.symm, hne12, hne12.symm, add_zero, zero_add]
  have hder1 : (Polynomial.derivative G).coeff k = ((k + 1 : ℕ) : ℝ) * G.coeff (k + 1) := by
    rw [Polynomial.coeff_derivative]; push_cast; ring
  have hder2 : (Polynomial.derivative (Polynomial.derivative G)).coeff k = ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * G.coeff (k + 2) := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]; push_cast; ring
  have hfk1 : ((k + 1 : ℕ) : ℝ) = (Nat.factorial (k + 1) : ℝ) / (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hfk2 : ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) = (Nat.factorial (k + 2) : ℝ) / (Nat.factorial k : ℝ) := by
    rw [show k + 2 = (k + 1) + 1 by lia, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, hder1, hder2]
  rw [show d - d + k = k by lia, show d - (d - 1) + k = k + 1 by lia, show d - (d - 2) + k = k + 2 by lia, hfk2, hfk1, hfac1, hfac1_sub]
  have hd1_sub : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by lia : d ≠ 1))
  field_simp [hc, hd1_ne, hd2_ne, hd1_sub, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; ring

private lemma d4UnfactoredOp_natDegree_le {d : ℕ} (hd : 4 ≤ d) (β c w2 : ℝ) :
    (d4UnfactoredOp d β c w2).natDegree ≤ d := by
  let G : ℝ[X] := conjBlockSym d ((d : ℝ) * β)
  have hQ : ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C ((d : ℝ) * β)).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by rw [Polynomial.natDegree_pow_X_add_C]) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 2))
  have hGdeg : G.natDegree ≤ d := by
    dsimp only [G]; unfold conjBlockSym
    have hx : (Polynomial.X ^ (d - 2) : ℝ[X]).natDegree ≤ d - 2 := by rw [Polynomial.natDegree_X_pow]
    exact Polynomial.natDegree_mul_le.trans ((add_le_add hx hQ).trans_eq (Nat.sub_add_cancel (by lia : 2 ≤ d)))
  have h1 : (Polynomial.C (1 + w2) * Polynomial.derivative (Polynomial.derivative G)).natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ 1).trans ((Polynomial.natDegree_derivative_le G).trans ((Nat.sub_le _ 1).trans hGdeg))))
  have h2 : (Polynomial.C (2 * c) * Polynomial.derivative G).natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le G).trans ((Nat.sub_le _ 1).trans hGdeg))
  have h3 : (Polynomial.C (c ^ 2) * G).natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ G).trans hGdeg
  unfold d4UnfactoredOp; exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) h3)

private lemma d4UnfactoredOp_hyperbolic_of_quarticV {d : ℕ} (hd : 4 ≤ d) {L : ℝ} (hL : 0 < L)
    (hL2 : L ^ 2 = (d : ℝ)) (β c w2 : ℝ) (hVhyp : IsHyperbolicRealPoly (d4QuarticV d L β c w2)) :
    IsHyperbolicRealPoly (d4UnfactoredOp d β c w2) := by
  have hid := d4UnfactoredOp_comp_eq hd hL.ne' hL2 β c w2
  intro z hz
  let y : ℂ := (z + ((d : ℝ) : ℂ)) / (L : ℂ)
  have hy_sub : -((d : ℝ) : ℂ) + (L : ℂ) * y = z := by
    dsimp only [y]; field_simp [Complex.ofReal_ne_zero.mpr hL.ne']; push_cast; ring
  have hlin : Polynomial.aeval y (-Polynomial.C (d : ℝ) + Polynomial.C L * Polynomial.X) = z := by
    simp only [map_add, map_neg, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    exact hy_sub
  have hev_comp : Polynomial.aeval y ((d4UnfactoredOp d β c w2).comp (-Polynomial.C (d : ℝ) + Polynomial.C L * Polynomial.X)) = 0 := by
    rw [Polynomial.aeval_comp, hlin]; exact hz
  rw [hid, map_mul, map_mul] at hev_comp
  rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, map_pow, hlin] at hev_comp
  have hdC : (((d : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hd))))
  rcases mul_eq_zero.mp hev_comp with hpow | hVy
  · have hpow' := (mul_eq_zero.mp hpow).resolve_left hdC
    rcases eq_or_lt_of_le (Nat.zero_le (d - 4)) with h0 | _
    · rw [← h0, pow_zero] at hpow'; exact absurd hpow' one_ne_zero
    · rw [eq_zero_of_pow_eq_zero hpow', Complex.zero_im]
  · rw [hy_sub.symm, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hVhyp y hVy, mul_zero]

private lemma d4IdealQuartic_zero_one_factorization (θ : ℝ) :
    ∃ r₁ r₂ r₃ r₄ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      d4IdealQuartic 0 1 θ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C r₄) ∧
      IsHyperbolicRealPoly (d4IdealQuartic 0 1 θ) := by
  let s2 : ℝ := Real.sqrt 2; have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_gt : 0 < 2 - s2 := by have : 0 < s2 := Real.sqrt_pos.mpr (by norm_num); nlinarith
  let a_plus : ℝ := Real.sqrt (θ ^ 2 + 4 * (2 + s2)); let a_minus : ℝ := Real.sqrt (θ ^ 2 + 4 * (2 - s2))
  have ha_plus_sq : a_plus ^ 2 = θ ^ 2 + 4 * (2 + s2) := Real.sq_sqrt (by positivity)
  have ha_minus_sq : a_minus ^ 2 = θ ^ 2 + 4 * (2 - s2) := Real.sq_sqrt (by positivity)
  have ha_lt : a_minus < a_plus := Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  have ha_minus_pos : 0 < a_minus := Real.sqrt_pos.mpr (by positivity)
  let r₁ := (θ - a_plus) / 2; let r₂ := (θ - a_minus) / 2; let r₃ := (θ + a_minus) / 2; let r₄ := (θ + a_plus) / 2
  have hfac : d4IdealQuartic 0 1 θ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C r₄) :=
    Polynomial.funext fun y => by
      dsimp only [d4IdealQuartic, r₁, r₂, r₃, r₄]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      have hid_alg : (y ^ 2 + 0) * ((y - θ) ^ 2 + (1 - 1)) - 4 * y * (y - θ) + 2 - (y - (θ - a_plus) / 2) * (y - (θ - a_minus) / 2) * (y - (θ + a_minus) / 2) * (y - (θ + a_plus) / 2) =
          -((y ^ 2 - θ * y - 2 + s2) * (θ ^ 2 + 8 + 4 * s2 - a_plus ^ 2) / 4 +
            (y ^ 2 - θ * y - 2 - s2 + (θ ^ 2 + 8 + 4 * s2 - a_plus ^ 2) / 4) * (θ ^ 2 + 8 - 4 * s2 - a_minus ^ 2) / 4) + (s2 ^ 2 - 2) := by ring
      rw [← sub_eq_zero, hid_alg, ha_plus_sq, ha_minus_sq, hs2_sq]; ring
  refine ⟨r₁, r₂, r₃, r₄, by dsimp [r₁, r₂]; linarith, by dsimp [r₂, r₃]; linarith, by dsimp [r₃, r₄]; linarith, hfac, fun z hz => ?_⟩
  rw [hfac] at hz; simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with ((h1 | h2) | h3) | h4 <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> exact Complex.ofReal_im _

private lemma d4IdealQuartic_eval_pt_le {β κ θ K y : ℝ} (hβ : 0 ≤ β) (hκ : 1 ≤ κ)
    (hy : y * (y - θ) = 2) (hyK : |y| ≤ K) (hythK : |y - θ| ≤ K) :
    (d4IdealQuartic β κ θ).eval y ≤ -2 + (β + κ - 1) * K ^ 2 + β * (κ - 1) := by
  have hev : (d4IdealQuartic β κ θ).eval y = -2 + (κ - 1) * y ^ 2 + β * (y - θ) ^ 2 + β * (κ - 1) := by
    unfold d4IdealQuartic; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rw [show (y ^ 2 + β) * ((y - θ) ^ 2 + (κ - 1)) - 4 * y * (y - θ) + 2 = (y * (y - θ)) ^ 2 - 4 * (y * (y - θ)) + 2 + (κ - 1) * y ^ 2 + β * (y - θ) ^ 2 + β * (κ - 1) by ring, hy]; ring
  have hy2 : y ^ 2 ≤ K ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hyK 2
  have hyth2 : (y - θ) ^ 2 ≤ K ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hythK 2
  rw [hev]; linarith [mul_le_mul_of_nonneg_left hy2 (by linarith : 0 ≤ κ - 1), mul_le_mul_of_nonneg_left hyth2 hβ]

private lemma quartic_pos_of_abs_ge {V : ℝ[X]} (hdeg4 : V.natDegree = 4) (hlead4 : 0 < V.coeff 4) (y_minus y_plus : ℝ) :
    let M : ℝ := (|V.coeff 0| + |V.coeff 1| + |V.coeff 2| + |V.coeff 3| + 1) / V.coeff 4 + |y_minus| + |y_plus| + 2
    0 < M ∧ ∀ s : ℝ, M ≤ |s| → 0 < V.eval s := by
  intro M
  have hM_nn : 0 < M := by dsimp only [M]; positivity
  refine ⟨hM_nn, fun s hs => ?_⟩
  have h0_nn : 0 ≤ (|V.coeff 0| + |V.coeff 1| + |V.coeff 2| + |V.coeff 3| + 1) / V.coeff 4 := by positivity
  have hy_nn : 0 ≤ |y_minus| + |y_plus| := by positivity
  have hs1 : 1 ≤ |s| := by dsimp only [M] at hs; linarith
  have hsum : V.eval s = V.coeff 0 + V.coeff 1 * s + V.coeff 2 * s ^ 2 + V.coeff 3 * s ^ 3 + V.coeff 4 * s ^ 4 := by
    rw [Polynomial.eval_eq_sum_range, hdeg4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hs3_pos : 0 < |s| ^ 3 := pow_pos (by linarith) 3
  have h0 : -V.coeff 0 ≤ |V.coeff 0| * |s| ^ 3 := by nlinarith [neg_le_abs (V.coeff 0), abs_nonneg (V.coeff 0), (one_le_pow₀ (n := 3) hs1)]
  have h1 : -(V.coeff 1 * s) ≤ |V.coeff 1| * |s| ^ 3 :=
    (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [hs1, mul_nonneg (by linarith : 0 ≤ |s| - 1) (by linarith : 0 ≤ |s| + 1)]) (abs_nonneg _)))
  have h2 : -(V.coeff 2 * s ^ 2) ≤ |V.coeff 2| * |s| ^ 3 := (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; exact mul_le_mul_of_nonneg_left (by rw [← sq_abs s]; nlinarith) (abs_nonneg _))
  have h3 : -(V.coeff 3 * s ^ 3) ≤ |V.coeff 3| * |s| ^ 3 := (neg_le_abs _).trans_eq (by rw [abs_mul, abs_pow])
  have hdom : |V.coeff 0| + |V.coeff 1| + |V.coeff 2| + |V.coeff 3| < V.coeff 4 * |s| := by
    have h4 : (|V.coeff 0| + |V.coeff 1| + |V.coeff 2| + |V.coeff 3| + 1) / V.coeff 4 < |s| := by dsimp only [M] at hs; linarith [hy_nn]
    linarith [(div_lt_iff₀ hlead4).mp h4]
  have hdom3 : (|V.coeff 0| + |V.coeff 1| + |V.coeff 2| + |V.coeff 3|) * |s| ^ 3 < V.coeff 4 * (|s| * |s| ^ 3) :=
    (mul_lt_mul_of_pos_right hdom hs3_pos).trans_eq (mul_assoc _ _ _)
  rw [hsum, show s ^ 4 = |s| * |s| ^ 3 by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, ← sq_abs s]; ring]
  linarith [h0, h1, h2, h3, hdom3]

private lemma d4IdealQuartic_perturbation_hyperbolic (β κ θ E : ℝ) (V : ℝ[X]) (hβ : 0 ≤ β) (hκ : 1 ≤ κ) :
    let K : ℝ := |θ| + 2; let y_minus : ℝ := (θ - Real.sqrt (θ ^ 2 + 8)) / 2; let y_plus : ℝ := (θ + Real.sqrt (θ ^ 2 + 8)) / 2
    (d4IdealQuartic β κ θ).eval y_minus ≤ -2 + (β + κ - 1) * K ^ 2 + β * (κ - 1) ∧
    (d4IdealQuartic β κ θ).eval y_plus ≤ -2 + (β + κ - 1) * K ^ 2 + β * (κ - 1) ∧
    (-2 + (β + κ - 1) * K ^ 2 + β * (κ - 1) + E < 0 → E < 2 + β * (θ ^ 2 + κ - 1) → V.natDegree = 4 → 0 < V.coeff 4 →
     |V.eval y_minus - (d4IdealQuartic β κ θ).eval y_minus| ≤ E → |V.eval 0 - (d4IdealQuartic β κ θ).eval 0| ≤ E →
     |V.eval y_plus - (d4IdealQuartic β κ θ).eval y_plus| ≤ E → IsHyperbolicRealPoly V) := by
  intro K y_minus y_plus
  have hsq8 : Real.sqrt (θ ^ 2 + 8) ^ 2 = θ ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hsqrt_le : Real.sqrt (θ ^ 2 + 8) ≤ |θ| + 4 := (Real.sqrt_le_sqrt (by nlinarith [sq_abs θ, abs_nonneg θ] : θ ^ 2 + 8 ≤ (|θ| + 4) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hym_bd : |y_minus| ≤ K := by
    have h1 : |θ - Real.sqrt (θ ^ 2 + 8)| ≤ |θ| + Real.sqrt (θ ^ 2 + 8) := (abs_add_le θ (-Real.sqrt (θ ^ 2 + 8))).trans_eq (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)])
    dsimp only [y_minus, K]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hyp_bd : |y_plus| ≤ K := by
    have h1 : |θ + Real.sqrt (θ ^ 2 + 8)| ≤ |θ| + Real.sqrt (θ ^ 2 + 8) := (abs_add_le θ (Real.sqrt (θ ^ 2 + 8))).trans_eq (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
    dsimp only [y_plus, K]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hym_eq : y_minus * (y_minus - θ) = 2 := by rw [show y_minus * (y_minus - θ) = (Real.sqrt (θ ^ 2 + 8) ^ 2 - θ ^ 2) / 4 by dsimp [y_minus]; ring, hsq8]; ring
  have hyp_eq : y_plus * (y_plus - θ) = 2 := by rw [show y_plus * (y_plus - θ) = (Real.sqrt (θ ^ 2 + 8) ^ 2 - θ ^ 2) / 4 by dsimp [y_plus]; ring, hsq8]; ring
  have hym_eval := d4IdealQuartic_eval_pt_le hβ hκ hym_eq hym_bd (by rw [show y_minus - θ = -y_plus by dsimp [y_minus, y_plus]; ring, abs_neg]; exact hyp_bd)
  have hyp_eval := d4IdealQuartic_eval_pt_le hβ hκ hyp_eq hyp_bd (by rw [show y_plus - θ = -y_minus by dsimp [y_minus, y_plus]; ring, abs_neg]; exact hym_bd)
  refine ⟨hym_eval, hyp_eval, fun hneg hpos hdeg4 hlead4 hdm hd0 hdp => ?_⟩
  have hVm : V.eval y_minus < 0 := by have := (abs_le.mp hdm).2; linarith
  have hVp : V.eval y_plus < 0 := by have := (abs_le.mp hdp).2; linarith
  have hV0 : 0 < V.eval 0 := by have := (abs_le.mp hd0).1; linarith [show (d4IdealQuartic β κ θ).eval 0 = 2 + β * (θ ^ 2 + κ - 1) by unfold d4IdealQuartic; simp; ring]
  have hθ_lt : |θ| < Real.sqrt (θ ^ 2 + 8) := by rw [← Real.sqrt_sq (abs_nonneg θ), sq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg θ) (by linarith)
  have hy_neg : y_minus < 0 := by dsimp only [y_minus]; linarith [le_abs_self θ]
  have hy_pos : 0 < y_plus := by dsimp only [y_plus]; linarith [neg_le_abs θ]
  let M : ℝ := (|V.coeff 0| + |V.coeff 1| + |V.coeff 2| + |V.coeff 3| + 1) / V.coeff 4 + |y_minus| + |y_plus| + 2
  obtain ⟨hM_nn, hbd_ev⟩ := quartic_pos_of_abs_ge hdeg4 hlead4 y_minus y_plus
  have hVmR := hbd_ev (-M) (by rw [abs_neg, abs_of_pos hM_nn]); have hVpR := hbd_ev M (by rw [abs_of_pos hM_nn])
  let x : ℕ → ℝ := fun j => match j with | 0 => -M | 1 => y_minus | 2 => 0 | 3 => y_plus | _ => M
  refine isHyperbolicRealPoly_of_strict_sign_alternation (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg4; norm_num at hdeg4) hdeg4 x (fun i hi => ?_) (fun j hj => ?_)
  · rcases i with _ | _ | _ | _ | _
    · change -M < y_minus; dsimp only [M]
      have h1nn : 0 ≤ (|V.coeff 0| + |V.coeff 1| + |V.coeff 2| + |V.coeff 3| + 1) / V.coeff 4 := by positivity
      linarith [abs_nonneg y_plus, neg_le_abs y_minus]
    · exact hy_neg
    · exact hy_pos
    · change y_plus < M; dsimp only [M]
      have h1nn : 0 ≤ (|V.coeff 0| + |V.coeff 1| + |V.coeff 2| + |V.coeff 3| + 1) / V.coeff 4 := by positivity
      linarith [abs_nonneg y_minus, le_abs_self y_plus]
    · lia
  · rcases j with _ | _ | _ | _ | _ | _
    · exact ⟨fun _ => hVmR, fun h => absurd rfl h⟩
    · exact ⟨fun h => absurd h (by norm_num), fun _ => hVm⟩
    · exact ⟨fun _ => hV0, fun h => absurd rfl h⟩
    · exact ⟨fun h => absurd h (by norm_num), fun _ => hVp⟩
    · exact ⟨fun _ => hVpR, fun h => absurd rfl h⟩
    · lia

/-- **`GRH59b.2b` (Conjugate–Conjugate Quartic `(D4)` Identity, Ideal Factorization, Perturbative Margin & Walsh Restoration):** -/
theorem conjugate_quartic_D4_identity_and_walsh_restoration :
    (∀ {d : ℕ}, 4 ≤ d → ∀ {L : ℝ}, L ≠ 0 → L ^ 2 = (d : ℝ) → ∀ (β c w2 : ℝ),
      (d4UnfactoredOp d β c w2).comp (-Polynomial.C (d : ℝ) + Polynomial.C L * Polynomial.X) =
        Polynomial.C ((d : ℝ) ^ 2) * (-Polynomial.C (d : ℝ) + Polynomial.C L * Polynomial.X) ^ (d - 4) * d4QuarticV d L β c w2) ∧
    (∀ {d : ℕ}, 2 ≤ d → ∀ (G : ℝ[X]) {c : ℝ}, c ≠ 0 → ∀ (w2 : ℝ),
      walshAddConv d G (d4SecondBlock d c w2) = Polynomial.C (c⁻¹ ^ 2) *
        (Polynomial.C (1 + w2) * Polynomial.derivative (Polynomial.derivative G) + Polynomial.C (2 * c) * Polynomial.derivative G + Polynomial.C (c ^ 2) * G)) ∧
    (∀ θ : ℝ, ∃ r₁ r₂ r₃ r₄ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      d4IdealQuartic 0 1 θ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C r₄) ∧
      IsHyperbolicRealPoly (d4IdealQuartic 0 1 θ)) ∧
    (∀ (β κ θ E : ℝ) (V : ℝ[X]), 0 ≤ β → 1 ≤ κ →
      let K : ℝ := |θ| + 2; let y_minus : ℝ := (θ - Real.sqrt (θ ^ 2 + 8)) / 2; let y_plus : ℝ := (θ + Real.sqrt (θ ^ 2 + 8)) / 2
      (d4IdealQuartic β κ θ).eval y_minus ≤ -2 + (β + κ - 1) * K ^ 2 + β * (κ - 1) ∧
      (d4IdealQuartic β κ θ).eval y_plus ≤ -2 + (β + κ - 1) * K ^ 2 + β * (κ - 1) ∧
      (-2 + (β + κ - 1) * K ^ 2 + β * (κ - 1) + E < 0 → E < 2 + β * (θ ^ 2 + κ - 1) → V.natDegree = 4 → 0 < V.coeff 4 →
       |V.eval y_minus - (d4IdealQuartic β κ θ).eval y_minus| ≤ E → |V.eval 0 - (d4IdealQuartic β κ θ).eval 0| ≤ E →
       |V.eval y_plus - (d4IdealQuartic β κ θ).eval y_plus| ≤ E → IsHyperbolicRealPoly V)) ∧
    (∀ {d : ℕ}, 4 ≤ d → ∀ {L : ℝ}, 0 < L → L ^ 2 = (d : ℝ) → ∀ {β c w2 : ℝ}, IsHyperbolicRealPoly (d4QuarticV d L β c w2) →
      IsHyperbolicRealPoly (d4UnfactoredOp d β c w2) ∧
      (∀ P : Polynomial ℝ, IsHyperbolicRealPoly P → P.natDegree = d → walshAddConv d P (d4UnfactoredOp d β c w2) ≠ 0 →
        IsHyperbolicRealPoly (walshAddConv d P (d4UnfactoredOp d β c w2)))) := by
  refine ⟨fun {d} hd {L} hL hL2 => d4UnfactoredOp_comp_eq hd hL hL2, fun {d} hd G {c} hc w2 => walshAddConv_d4SecondBlock_eq hd G hc w2, d4IdealQuartic_zero_one_factorization, d4IdealQuartic_perturbation_hyperbolic, ?_⟩
  · intro d hd L hL hL2 β c w2 hVhyp
    have hdeg_op := d4UnfactoredOp_natDegree_le hd β c w2
    have hOp_hyp := d4UnfactoredOp_hyperbolic_of_quarticV hd hL hL2 β c w2 hVhyp
    exact ⟨hOp_hyp, fun P hP hPdeg hne => walshAddConv_hyperbolic_of_hyperbolic (by lia) hP hOp_hyp hPdeg hdeg_op hne⟩

-- ============================================================================
-- SECTION 3: `Q3-OBS` FIXED-OFF-LINE & FINITE-HEIGHT `D(T) < ∞` OBSTRUCTIONS
-- ============================================================================

private lemma d4QuarticV_c1_sos_eq {d : ℕ} {L : ℝ} (hL : L ≠ 0) (hL2 : L ^ 2 = (d : ℝ)) {β w : ℝ}
    (hβ : β = ((d : ℝ) - 1) * w - 1) :
    d4QuarticV d L β 1 w = (Polynomial.X ^ 2 + Polynomial.C (β - 4)) ^ 2 + (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * β / L)) ^ 2 +
      Polynomial.C (8 * β - 4 * w * β - 4 * β ^ 2 / (d : ℝ) - 14 + 2 * w + 6 * (1 + w) * β / (d : ℝ)) := Polynomial.funext fun y => by
  dsimp only [d4QuarticV]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  rw [hβ, show (d : ℝ) = L ^ 2 from hL2.symm]; field_simp [hL]; ring

/-- **`Q3-OBS` Fixed-Off-Line-Source & Finite-Height `D(T) < ∞` Obstructions (`GRH59b.3`):** -/
theorem q3_obs_fixed_offline_and_finite_height_obstructions :
    (∀ {w : ℝ}, 0 < w → ∀ {d : ℕ}, 1 + 1 / w < (d : ℝ) →
      0 < (d : ℝ) * ((d - 1 : ℝ) * w - 1) ∧ ¬ IsHyperbolicRealPoly (conjBlockSym d ((d : ℝ) * (((d : ℝ) - 1) * w - 1)))) ∧
    (∀ {w : ℝ}, 0 < w → w ≤ 1 / 2 → ∀ {d : ℕ}, 4 ≤ d → ∀ {L : ℝ}, L ≠ 0 → L ^ 2 = (d : ℝ) →
      let β : ℝ := ((d : ℝ) - 1) * w - 1
      4 ≤ β → (∀ y : ℝ, 2 < (d4QuarticV d L β 1 w).eval y) ∧ ¬ IsHyperbolicRealPoly (d4QuarticV d L β 1 w)) ∧
    ((∀ y : ℝ, 2 < (d4QuarticV 529 23 (((529 : ℝ) - 1) * (1 / 100) - 1) 1 (1 / 100)).eval y) ∧
     (∀ y : ℝ, 2 < (d4QuarticV 1024 32 (((1024 : ℝ) - 1) * (1 / 100) - 1) 1 (1 / 100)).eval y)) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < Real.pi / 2 → let D_cap : ℕ := Nat.floor (1 / Real.sin δ ^ 2)
      (∀ d : ℕ, (d : ℝ) * Real.sin δ ^ 2 ≤ 1 → d ≤ D_cap) ∧
      (∀ d : ℕ, max D_cap 1 < d → ¬ IsHyperbolicRealPoly (jensenPoly (polyGamma ((Polynomial.X + 1) ^ 2 + Polynomial.C (Real.tan δ ^ 2))) d 0))) := by
  have hD4_sos : ∀ {w : ℝ}, 0 < w → w ≤ 1 / 2 → ∀ {d : ℕ}, 4 ≤ d → ∀ {L : ℝ}, L ≠ 0 → L ^ 2 = (d : ℝ) →
      let β : ℝ := ((d : ℝ) - 1) * w - 1
      4 ≤ β → (∀ y : ℝ, 2 < (d4QuarticV d L β 1 w).eval y) ∧ ¬ IsHyperbolicRealPoly (d4QuarticV d L β 1 w) := by
    intro w hw0 hw2 d hd L hL hL2 β hβ4; have hsos := d4QuarticV_c1_sos_eq hL hL2 (rfl : β = ((d : ℝ) - 1) * w - 1)
    have hV_gt : ∀ y : ℝ, 2 < (d4QuarticV d L β 1 w).eval y := fun y => by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by lia)
      have hsq_bd : 4 * β ^ 2 / (d : ℝ) < 4 * w * β := by rw [div_lt_iff₀ hd_pos]; nlinarith [show β < (d : ℝ) * w by dsimp only [β]; linarith]
      have h6 : 0 ≤ 6 * (1 + w) * β / (d : ℝ) := by positivity
      have hrem : 2 < 8 * β - 4 * w * β - 4 * β ^ 2 / (d : ℝ) - 14 + 2 * w + 6 * (1 + w) * β / (d : ℝ) := by
        linarith [mul_nonneg (by linarith : 0 ≤ β - 4) (by linarith : 0 ≤ 1 - w)]
      rw [hsos]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      linarith [sq_nonneg (y ^ 2 + (β - 4)), sq_nonneg (2 * y - 2 * β / L)]
    refine ⟨hV_gt, fun hhyp => ?_⟩
    have hdeg4 : (d4QuarticV d L β 1 w).natDegree = 4 := by
      let P₁ : ℝ[X] := (Polynomial.X ^ 2 + Polynomial.C (β - 4)) ^ 2
      let P₂ : ℝ[X] := (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * β / L)) ^ 2 +
        Polynomial.C (8 * β - 4 * w * β - 4 * β ^ 2 / (d : ℝ) - 14 + 2 * w + 6 * (1 + w) * β / (d : ℝ))
      have hP1d : P₁.natDegree = 4 := by
        dsimp only [P₁]; rw [Polynomial.natDegree_pow, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_X_pow]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; norm_num
      have hlin : (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * β / L)).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X]))
          (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
      have hP2d : P₂.natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hlin))
          (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 2))
      rw [hsos, add_assoc]; change (P₁ + P₂).natDegree = 4; rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by lia), hP1d]
    let VC := (d4QuarticV d L β 1 w).map (algebraMap ℝ ℂ)
    have hVC_deg : VC.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg4; norm_num at hdeg4), Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg4]; norm_num
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root VC hVC_deg
    have hzae : Polynomial.aeval z (d4QuarticV d L β 1 w) = 0 := by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hz
    have hevR : (d4QuarticV d L β 1 w).eval z.re = 0 := by
      have hz_r : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (hhyp z hzae)
      rw [hz_r, Polynomial.aeval_def, Polynomial.eval₂_hom] at hzae; exact Complex.ofReal_eq_zero.mp hzae
    exact absurd hevR (by linarith [hV_gt z.re] : (d4QuarticV d L β 1 w).eval z.re ≠ 0)
  refine ⟨?_, hD4_sos, ?_, ?_⟩
  · intro w hw d hd; have hd_pos : 0 < (d : ℝ) := by linarith [one_div_pos.mpr hw]
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hle1 : (d : ℝ) ≤ 1 := by exact_mod_cast (by lia : d ≤ 1)
      linarith [one_div_pos.mpr hw]
    have hBstar : 0 < (d : ℝ) * (((d : ℝ) - 1) * w - 1) := mul_pos hd_pos (by linarith [(div_lt_iff₀ hw).mp (by linarith : 1 / w < (d : ℝ) - 1)])
    refine ⟨hBstar, ?_⟩
    rcases lt_or_ge d 3 with hdlt | hd3
    · have hd_eq : d = 2 := by lia
      subst hd_eq
      intro hhyp
      let B : ℝ := (2 : ℝ) * (((2 : ℝ) - 1) * w - 1)
      have hB_pos : 0 < B := hBstar
      let z : ℂ := (-2 : ℂ) + Complex.I * (Real.sqrt B : ℂ)
      have hz_ae : Polynomial.aeval z (conjBlockSym 2 B) = 0 := by
        unfold conjBlockSym
        simp only [Nat.sub_self, pow_zero, one_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
        push_cast; dsimp only [z]
        rw [show ((-2 : ℂ) + Complex.I * (Real.sqrt B : ℂ) + 2) ^ 2 = (Complex.I * (Real.sqrt B : ℂ)) ^ 2 by ring,
          mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, Real.sq_sqrt hB_pos.le, neg_add_cancel]
      have him := hhyp z hz_ae
      have hsq_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
      have hzim : z.im = Real.sqrt B := by simp [z]
      linarith
    · exact walsh_matchedFactor_conjugateBlock_hyperbolic_allDeg.1 hd3 hBstar
  · exact ⟨(hD4_sos (w := 1 / 100) (d := 529) (L := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
      (hD4_sos (w := 1 / 100) (d := 1024) (L := 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1⟩
  · intro δ hδ0 hδ1 D_cap; have hsin2_pos : 0 < Real.sin δ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hδ0 (hδ1.trans (by linarith [Real.pi_pos])))
    refine ⟨fun d hd => Nat.le_floor ((le_div_iff₀ hsin2_pos).mpr hd), fun d hd hhyp => ?_⟩
    have hd1 : 1 ≤ d := by have := le_max_right D_cap 1; lia
    have hsin_gt : 1 < (d : ℝ) * Real.sin δ ^ 2 := (div_lt_iff₀ hsin2_pos).mp ((Nat.floor_lt (by positivity)).mp (lt_of_le_of_lt (le_max_left _ _) hd))
    have htan_gt : 1 < ((d : ℝ) - 1) * Real.tan δ ^ 2 := by by_contra hle; exact absurd ((sin_sq_le_inv_iff_tan_sq hδ1 (by linarith [Real.pi_pos])).mpr (not_lt.mp hle)) (not_le.mpr hsin_gt)
    have hcond : 1 ^ 2 + Real.tan δ ^ 2 < (d : ℝ) * Real.tan δ ^ 2 := by linarith
    have hiff := (chasse_quadratic_discriminant_iff (r := 1) (b := Real.tan δ) one_pos hd1).2.mp
    rw [show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp] at hhyp
    rcases hiff hhyp with rfl | hle
    · have := le_max_right D_cap 1; lia
    · linarith

end

#print axioms chasse_family_primitiveChar_and_dedekind_sectors
#print axioms multiDonor_D1_D2_D3_walsh_restoration
#print axioms conjugate_quartic_D4_identity_and_walsh_restoration
#print axioms q3_obs_fixed_offline_and_finite_height_obstructions

end ExactFlickerTheorem.RiemannHypothesis.Research.ChasseSectorAndQuarticWalshRestorationEngine
