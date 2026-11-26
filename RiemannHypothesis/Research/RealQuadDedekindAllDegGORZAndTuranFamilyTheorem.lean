module

public import RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers
public import RiemannHypothesis.Research.RealQuadDedekindBesselKernelBridge
public import RiemannHypothesis.Research.RealQuadDedekindTailLogEngine
public import RiemannHypothesis.Research.ParametricLogConcaveTuranEngine
public import RiemannHypothesis.Research.DirichletUniformTailAndDampedTuranEngine
public import RiemannHypothesis.Research.DirichletCharTuranEngine
public import RiemannHypothesis.Research.ImaginaryQuadDedekindAllDegGORZTheorem
public import RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems
public import RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
public import RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
public import RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
public import RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
public import RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants
public import RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import Topologies.Domains.SignedIntegerDomains
public import Topologies.ComplexExtensionTopology
public import Operations.OMC.NegativePseudoPrimeParityBridge
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
public import RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindAllDegGORZAndTuranFamilyTheorem

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindAllDegGORZTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers
open ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindTailLogEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ParametricLogConcaveTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletUniformTailAndDampedTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

@[expose] public section

/-!
# `GRH25.3` — Universal ALL-Quadratic Dedekind GORZ (`ℚ(√d)` Real + Imag) & Infinite Turán Families

Completes Lane G3 unconditionally:
1. `dedekindQuadJensenGamma_even_eq_halfKernel_moments`: exact half-scale geometric scaling law
   `dedekindQuadJensenGamma D χZ .even0 n = 2 * 4^n * γ_{half}(n)`.
2. `universal_real_quad_dedekind_all_deg_gorz`: universal all-degree (`∀ d ≥ 1`) eventual Jensen
   hyperbolicity for **EVERY** real quadratic number field `ℚ(√d)` (`D ≥ 2`, `χ.Even`).
3. `universal_all_quadratic_dedekind_all_deg_gorz`: unified theorem for **ALL** quadratic fields
   (real AND imaginary, `χ.Even` `.even0` OR `χ.Odd` `.odd1`).
4. `flagship_all_quadratic_dedekind_gorz_and_rh_grh`: unconditional all-degree GORZ + Pólya–Jensen
   `RH ∧ GRH(χ)` bridges across `{-3, -4, -7, -8, -11, +5, +8, +12, +13, +17}` PLUS inert `+53`
   (`realParityTheta 53 χ₅₃ .even0 1 < 0` + unconditional all-degree GORZ on `ℚ(√53)`).
5. Parametric `L''' ≤ 0` & infinite Turán hyperbolicity families (log-products, hyperbolic-Gaussian,
   universal Dirichlet tail `x_D ≥ 2`, `cosh`-damped `[β₀, ∞)` Dirichlet family).
6. Countercase-proves-forward-case theorem (`turan_violation_countercase_breaks_deg2_hyperbolic`) and
   `dedekind_spectral_absorber_and_grh8_bridge` wiring `#140`, `#141`, `#148`, `GRH6`, `GRH8`.
-/

-- ============================================================================
-- SECTION 1: HALF-SCALE BINOMIAL MOMENT IDENTITY FOR REAL QUADRATIC FIELDS
-- ============================================================================

private theorem rq_integral_odd_real_eq_zero {h : ℝ → ℝ} (hodd : ∀ x : ℝ, h (-x) = -h x) :
    (∫ x : ℝ, h x) = 0 := by
  have hneg : (∫ x : ℝ, h (-x)) = ∫ x : ℝ, h x := MeasureTheory.integral_neg_eq_self h volume
  have heq : (∫ x : ℝ, h (-x)) = ∫ x : ℝ, -h x := integral_congr_ae (Eventually.of_forall hodd)
  rw [heq, integral_neg] at hneg
  linarith

private theorem rq_integrable_of_even_Ioi {h : ℝ → ℝ} (hev : ∀ x : ℝ, h (-x) = h x)
    (hioi : IntegrableOn h (Set.Ioi 0)) : Integrable h := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := h) (s := Set.Ioi 0)
  have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; exact neg_pos
  have hiio : IntegrableOn h (Set.Iio 0) := by
    change IntegrableOn (h ∘ Neg.neg) ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0) ↔ IntegrableOn h (Set.Ioi 0) at hmp
    rw [hpre] at hmp
    exact (hmp.mpr hioi).congr_fun (fun x _ => hev x) measurableSet_Iio
  have hsing : IntegrableOn h ({0} : Set ℝ) := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr Real.volume_singleton]
    exact integrable_zero_measure
  have hcov : (Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi (0 : ℝ) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
      iff_true]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hx
  rw [← integrableOn_univ, ← hcov]
  exact (hiio.union hsing).union hioi

private theorem rq_integral_even_real_eq_two_Ioi {h : ℝ → ℝ} (hh : Integrable h)
    (heven : ∀ x : ℝ, h (-x) = h x) :
    (∫ x : ℝ, h x) = 2 * ∫ x in Set.Ioi (0 : ℝ), h x := by
  have hsplit : (∫ x in Set.Iic (0 : ℝ), h x) + ∫ x in Set.Ioi (0 : ℝ), h x = ∫ x : ℝ, h x := by
    simpa only [compl_Iic] using MeasureTheory.integral_add_compl measurableSet_Iic hh
  have hiic : (∫ x in Set.Iic (0 : ℝ), h x) = ∫ x in Set.Iio (0 : ℝ), h x := by
    rw [integral_Iic_eq_integral_Iio]
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding h (Set.Ioi 0)
  have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; exact neg_pos
  change (∫ x in ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0), h (-x)) = ∫ y in Set.Ioi 0, h y at hmp
  rw [hpre] at hmp
  have hneg : (∫ x in Set.Iio (0 : ℝ), h x) = ∫ x in Set.Ioi (0 : ℝ), h x := by
    calc (∫ x in Set.Iio (0 : ℝ), h x) = ∫ x in Set.Iio (0 : ℝ), h (-x) :=
          setIntegral_congr_fun measurableSet_Iio fun x _ => (heven x).symm
      _ = ∫ x in Set.Ioi (0 : ℝ), h x := hmp
  linarith

private theorem rq_factorial_choose_even_identity {n k : ℕ} (hk : k ≤ n) :
    ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * (Nat.choose (2 * n) (2 * k) : ℝ) *
        ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) *
        ((Nat.factorial (2 * (n - k)) : ℝ) / (Nat.factorial (n - k) : ℝ)) =
      (Nat.choose n k : ℝ) := by
  have h2k : 2 * k ≤ 2 * n := by linarith
  have h2sub : 2 * n - 2 * k = 2 * (n - k) := (Nat.mul_sub 2 n k).symm
  have hc1 : (Nat.choose (2 * n) (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) *
      (Nat.factorial (2 * (n - k)) : ℝ) = (Nat.factorial (2 * n) : ℝ) := by
    exact_mod_cast (h2sub ▸ Nat.choose_mul_factorial_mul_factorial h2k)
  have hc2 : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h2n : (Nat.factorial (2 * n) : ℝ) ≠ 0 := by positivity
  have hk_f : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hsub_f : (Nat.factorial (n - k) : ℝ) ≠ 0 := by positivity
  have h2k_f : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
  have h2sub_f : (Nat.factorial (2 * (n - k)) : ℝ) ≠ 0 := by positivity
  calc ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * (Nat.choose (2 * n) (2 * k) : ℝ) *
        ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) *
        ((Nat.factorial (2 * (n - k)) : ℝ) / (Nat.factorial (n - k) : ℝ))
      = ((Nat.choose (2 * n) (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) *
          (Nat.factorial (2 * (n - k)) : ℝ)) / (Nat.factorial (2 * n) : ℝ) *
        ((Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ))) := by ring
    _ = 1 * (Nat.choose n k : ℝ) := by
        rw [hc1, div_self h2n, ← hc2]; field_simp [hk_f, hsub_f]
    _ = (Nat.choose n k : ℝ) := one_mul _

private theorem rq_abs_add_pow_le_two_pow (v w : ℝ) (m : ℕ) :
    |v + w| ^ m ≤ (2 : ℝ) ^ m * (|v| ^ m + |w| ^ m) := by
  rcases le_total |v| |w| with h | h
  · have hsum : |v + w| ≤ 2 * |w| := (abs_add_le v w).trans (by linarith)
    have hp := pow_le_pow_left₀ (abs_nonneg _) hsum m
    rw [mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) m)) (by positivity))
  · have hsum : |v + w| ≤ 2 * |v| := (abs_add_le v w).trans (by linarith)
    have hp := pow_le_pow_left₀ (abs_nonneg _) hsum m
    rw [mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) m)) (by positivity))

private theorem sum_range_two_mul_split (F : ℕ → ℝ) :
    ∀ m : ℕ, ∑ j ∈ Finset.range (2 * m), F j =
      (∑ k ∈ Finset.range m, F (2 * k)) + ∑ k ∈ Finset.range m, F (2 * k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul_split F k, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private theorem rq_integrable_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x => ∑ i ∈ s, F i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert i s hi ih =>
    have hsi : (fun x => ∑ j ∈ insert i s, F j x) = fun x => F i x + ∑ j ∈ s, F j x :=
      funext fun _ => Finset.sum_insert hi
    rw [hsi]
    exact (hF i (Finset.mem_insert_self i s)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem rq_integral_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    (∫ a : α, ∑ i ∈ s, F i a ∂μ) = ∑ i ∈ s, ∫ a : α, F i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | @insert i s hi ih =>
    have hsi : ∀ x : α, (∑ j ∈ insert i s, F j x) = F i x + ∑ j ∈ s, F j x := fun _ =>
      Finset.sum_insert hi
    simp_rw [hsi]
    have hFi : Integrable (F i) μ := hF i (Finset.mem_insert_self i s)
    have hFs : Integrable (fun x => ∑ j ∈ s, F j x) μ :=
      rq_integrable_finset_sum s F fun j hj => hF j (Finset.mem_insert_of_mem hj)
    rw [MeasureTheory.integral_add hFi hFs, ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi]

private theorem polyaKernelPhi_abs_pow_integrable (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * |polyaKernelPhi x|) := by
  have hphi_pos : ∀ x : ℝ, 0 < polyaKernelPhi x := polyaKernelPhi_pos_even_and_zero_derivs.2.1
  have hev : ∀ x : ℝ, |(-x)| ^ m * |polyaKernelPhi (-x)| = |x| ^ m * |polyaKernelPhi x| := fun x => by
    rw [abs_neg, polyaKernelPhi_pos_even_and_zero_derivs.1 x]
  have hioi : IntegrableOn (fun x : ℝ => |x| ^ m * |polyaKernelPhi x|) (Set.Ioi 0) :=
    (polyaKernelPhi_integrable_and_tendsto m).1.congr_fun
      (fun x hx => by rw [abs_of_pos (Set.mem_Ioi.mp hx), abs_of_pos (hphi_pos x)]) measurableSet_Ioi
  exact rq_integrable_of_even_Ioi hev hioi

private theorem charPolyaKernel_abs_pow_integrable {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (heven : χ.Even) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (m : ℕ) :
    Integrable (fun y : ℝ => |y| ^ m * |charPolyaKernel D χZ .even0 y|) := by
  have hint_all := charPolyaKernel_even_integrable_and_even hD2 hprim heven hinv hroot hlift
  have hcont : Continuous (fun y : ℝ => |y| ^ m * |charPolyaKernel D χZ .even0 y|) :=
    (continuous_abs.pow m).mul hint_all.2.1.abs
  have h0 : Integrable (fun y : ℝ => |charPolyaKernel D χZ .even0 y|) := by
    simpa only [mul_zero, pow_zero, one_mul] using hint_all.2.2.2.1 0
  have h2m := hint_all.2.2.2.1 m
  refine (h0.add h2m).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hsq : 0 ≤ y ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg y) m
  have hpow : |y| ^ m ≤ 1 + y ^ (2 * m) := by
    rcases le_total |y| 1 with hy1 | hy1
    · linarith [pow_le_one₀ (abs_nonneg y) hy1 (n := m)]
    · have h1 : |y| ^ m ≤ |y| ^ (2 * m) := pow_le_pow_right₀ hy1 (by linarith : m ≤ 2 * m)
      rw [pow_mul, sq_abs, ← pow_mul] at h1; linarith
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg y) m) (abs_nonneg _)),
    Pi.add_apply]
  calc |y| ^ m * |charPolyaKernel D χZ .even0 y|
      ≤ (1 + y ^ (2 * m)) * |charPolyaKernel D χZ .even0 y| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ = |charPolyaKernel D χZ .even0 y| + y ^ (2 * m) * |charPolyaKernel D χZ .even0 y| := by ring

/-- **Exact Half-Scale Binomial Convolution Moment Identity (`GRH25.3.1`):**
    For EVERY conductor `D ≥ 2` and EVERY even primitive real quadratic character `(χ, χZ)`:
    `dedekindQuadJensenGamma D χZ .even0 n = 2 * 4^n * ((n!/(2n)!) * ∫_{w > 0} w^(2n) * realQuadDedekindHalfKernel D χZ w)`. -/
theorem dedekindQuadJensenGamma_even_eq_halfKernel_moments {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (heven : χ.Even) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (n : ℕ) :
    dedekindQuadJensenGamma D χZ .even0 n =
      2 * (4 : ℝ) ^ n * (((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
        ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * n) * realQuadDedekindHalfKernel D χZ w) := by
  let f : ℝ → ℝ := polyaKernelPhi
  let g : ℝ → ℝ := charPolyaKernel D χZ .even0
  have hf_ev : ∀ v, f (-v) = f v := polyaKernelPhi_pos_even_and_zero_derivs.1
  have hg_ev_all := charPolyaKernel_even_integrable_and_even hD2 hprim heven hinv hroot hlift
  have hg_ev : ∀ w, g (-w) = g w := hg_ev_all.1
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun v => (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 v).continuousAt
  have hg_cont : Continuous g := hg_ev_all.2.1
  have hf_abs : ∀ m : ℕ, Integrable (fun v : ℝ => |v| ^ m * |f v|) := polyaKernelPhi_abs_pow_integrable
  have hg_abs : ∀ m : ℕ, Integrable (fun w : ℝ => |w| ^ m * |g w|) :=
    charPolyaKernel_abs_pow_integrable hD2 hprim heven hinv hroot hlift
  have hf0 : Integrable (fun v : ℝ => |f v|) := by simpa only [pow_zero, one_mul] using hf_abs 0
  have hg0 : Integrable (fun w : ℝ => |g w|) := by simpa only [pow_zero, one_mul] using hg_abs 0
  have hprod_vw : Integrable (Function.uncurry fun v w : ℝ => (v + w) ^ (2 * n) * (f v * g w)) := by
    have hbin : Integrable (Function.uncurry fun v w : ℝ =>
        (2 : ℝ) ^ (2 * n) * (|v| ^ (2 * n) * |f v| * |g w| + |f v| * (|w| ^ (2 * n) * |g w|))) := by
      have ha : Integrable (Function.uncurry fun v w : ℝ => (|v| ^ (2 * n) * |f v|) * |g w|) :=
        (hf_abs (2 * n)).mul_prod hg0
      have hb : Integrable (Function.uncurry fun v w : ℝ => |f v| * (|w| ^ (2 * n) * |g w|)) :=
        hf0.mul_prod (hg_abs (2 * n))
      exact (ha.add hb).const_mul _
    refine hbin.mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (Eventually.of_forall fun ⟨v, w⟩ => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have hpow := rq_abs_add_pow_le_two_pow v w (2 * n)
    calc |v + w| ^ (2 * n) * (|f v| * |g w|)
        ≤ ((2 : ℝ) ^ (2 * n) * (|v| ^ (2 * n) + |w| ^ (2 * n))) * (|f v| * |g w|) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (2 : ℝ) ^ (2 * n) * (|v| ^ (2 * n) * |f v| * |g w| + |f v| * (|w| ^ (2 * n) * |g w|)) := by ring
  have hprod_uv : Integrable (Function.uncurry fun u v : ℝ => u ^ (2 * n) * (f v * g (u - v))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun u v : ℝ => u ^ (2 * n) * (f v * g (u - v)))
        (volume.prod volume) := Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)
    change Integrable (Function.uncurry fun u v : ℝ => u ^ (2 * n) * (f v * g (u - v)))
      ((volume : Measure ℝ).prod volume)
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    have hvw_slices := (MeasureTheory.integrable_prod_iff hprod_vw.aestronglyMeasurable).mp hprod_vw
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · have hvw_v : Integrable (fun w : ℝ => (v + w) ^ (2 * n) * (f v * g w)) := by
        have hsum : Integrable (fun w : ℝ =>
            (2 : ℝ) ^ (2 * n) * (|v| ^ (2 * n) * |g w| + |w| ^ (2 * n) * |g w|) * |f v|) :=
          (((hg0.const_mul (|v| ^ (2 * n))).add (hg_abs (2 * n))).const_mul _).mul_const _
        refine hsum.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        have hpow := rq_abs_add_pow_le_two_pow v w (2 * n)
        calc |v + w| ^ (2 * n) * (|f v| * |g w|)
            ≤ ((2 : ℝ) ^ (2 * n) * (|v| ^ (2 * n) + |w| ^ (2 * n))) * (|f v| * |g w|) :=
              mul_le_mul_of_nonneg_right hpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = (2 : ℝ) ^ (2 * n) * (|v| ^ (2 * n) * |g w| + |w| ^ (2 * n) * |g w|) * |f v| := by ring
      exact (hvw_v.comp_sub_right v).congr (Eventually.of_forall fun u => by simp [add_sub_cancel])
    · refine hvw_slices.2.congr (Eventually.of_forall fun v => ?_)
      dsimp only [Function.uncurry]
      rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ => ‖u ^ (2 * n) * (f v * g (u - v))‖) v]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only; rw [add_sub_cancel_right, add_comm w v]
  have h_even_kernel : ∀ u : ℝ, dedekindQuadKernel D χZ .even0 (-u) = dedekindQuadKernel D χZ .even0 u := fun u => by
    unfold dedekindQuadKernel
    refine congrArg (HMul.hMul (1 / 2 : ℝ)) ?_
    have hev_fn : ∀ v : ℝ, f v * g (-u - v) = f (-v) * g (u - (-v)) := fun v => by
      rw [hf_ev v, show u - (-v) = -(-u - v) by ring, hg_ev (-u - v)]
    rw [integral_congr_ae (Eventually.of_forall hev_fn)]
    exact MeasureTheory.integral_neg_eq_self (fun v : ℝ => f v * g (u - v)) volume
  have hker_int : Integrable (fun u : ℝ => u ^ (2 * n) * dedekindQuadKernel D χZ .even0 u) := by
    refine (hprod_uv.const_mul (1 / 2 : ℝ)).integral_prod_left.congr (Eventually.of_forall fun u => ?_)
    unfold dedekindQuadKernel; dsimp only [Function.uncurry, f, g]
    calc ∫ (v : ℝ), (1 / 2 : ℝ) * (u ^ (2 * n) * (polyaKernelPhi v * charPolyaKernel D χZ .even0 (u - v)))
        = ∫ (v : ℝ), (u ^ (2 * n) * (1 / 2 : ℝ)) * (polyaKernelPhi v * charPolyaKernel D χZ .even0 (u - v)) :=
          integral_congr_ae (Eventually.of_forall fun v => by ring)
      _ = (u ^ (2 * n) * (1 / 2 : ℝ)) * ∫ (v : ℝ), polyaKernelPhi v * charPolyaKernel D χZ .even0 (u - v) :=
          integral_const_mul _ _
      _ = u ^ (2 * n) * ((1 / 2 : ℝ) * ∫ (v : ℝ), polyaKernelPhi v * charPolyaKernel D χZ .even0 (u - v)) := by ring
  have h_lhs_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * dedekindQuadKernel D χZ .even0 u) =
      (1 / 2 : ℝ) * ∫ u : ℝ, u ^ (2 * n) * dedekindQuadKernel D χZ .even0 u := by
    have hev_tot : ∀ u : ℝ, (-u) ^ (2 * n) * dedekindQuadKernel D χZ .even0 (-u) =
        u ^ (2 * n) * dedekindQuadKernel D χZ .even0 u := fun u => by
      rw [h_even_kernel u, pow_mul, neg_sq, ← pow_mul]
    linarith [rq_integral_even_real_eq_two_Ioi hker_int hev_tot]
  have h_fub : (∫ u : ℝ, u ^ (2 * n) * dedekindQuadKernel D χZ .even0 u) =
      (1 / 2 : ℝ) * ∫ v : ℝ, ∫ w : ℝ, (v + w) ^ (2 * n) * (f v * g w) := by
    have hrew : (∫ u : ℝ, u ^ (2 * n) * dedekindQuadKernel D χZ .even0 u) =
        (1 / 2 : ℝ) * ∫ u : ℝ, ∫ v : ℝ, u ^ (2 * n) * (f v * g (u - v)) := by
      calc (∫ u : ℝ, u ^ (2 * n) * dedekindQuadKernel D χZ .even0 u)
          = ∫ u : ℝ, (1 / 2 : ℝ) * (u ^ (2 * n) * ∫ v : ℝ, f v * g (u - v)) :=
            integral_congr_ae (Eventually.of_forall fun u => by unfold dedekindQuadKernel; dsimp only [f, g]; ring)
        _ = (1 / 2 : ℝ) * ∫ u : ℝ, u ^ (2 * n) * ∫ v : ℝ, f v * g (u - v) := integral_const_mul _ _
        _ = (1 / 2 : ℝ) * ∫ u : ℝ, ∫ v : ℝ, u ^ (2 * n) * (f v * g (u - v)) := by
            congr 1; refine integral_congr_ae (Eventually.of_forall fun u => (integral_const_mul _ _).symm)
    rw [hrew, MeasureTheory.integral_integral_swap hprod_uv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only [Function.uncurry]
    rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ => u ^ (2 * n) * (f v * g (u - v))) v]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only; rw [add_sub_cancel_right, add_comm w v]
  have h_exp_bin : (∫ v : ℝ, ∫ w : ℝ, (v + w) ^ (2 * n) * (f v * g w)) =
      ∑ m ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) m : ℝ) *
        ((∫ v : ℝ, v ^ m * f v) * (∫ w : ℝ, w ^ (2 * n - m) * g w)) := by
    have hterm_int : ∀ m : ℕ, Integrable (Function.uncurry fun v w : ℝ =>
        (Nat.choose (2 * n) m : ℝ) * ((v ^ m * f v) * (w ^ (2 * n - m) * g w))) := fun m => by
      have hv : Integrable (fun v : ℝ => v ^ m * f v) :=
        (hf_abs m).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_mul, abs_pow])
      have hw : Integrable (fun w : ℝ => w ^ (2 * n - m) * g w) :=
        (hg_abs (2 * n - m)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_mul, abs_pow])
      exact (hv.mul_prod hw).const_mul _
    have hsum_vw : (fun p : ℝ × ℝ => (p.1 + p.2) ^ (2 * n) * (f p.1 * g p.2)) =
        fun p : ℝ × ℝ => ∑ m ∈ Finset.range (2 * n + 1),
          (Nat.choose (2 * n) m : ℝ) * ((p.1 ^ m * f p.1) * (p.2 ^ (2 * n - m) * g p.2)) := by
      ext ⟨v, w⟩
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    calc (∫ v : ℝ, ∫ w : ℝ, (v + w) ^ (2 * n) * (f v * g w))
        = ∫ p : ℝ × ℝ, (p.1 + p.2) ^ (2 * n) * (f p.1 * g p.2) :=
          (MeasureTheory.integral_prod (fun p : ℝ × ℝ => (p.1 + p.2) ^ (2 * n) * (f p.1 * g p.2)) hprod_vw).symm
      _ = ∫ p : ℝ × ℝ, ∑ m ∈ Finset.range (2 * n + 1),
            (Nat.choose (2 * n) m : ℝ) * ((p.1 ^ m * f p.1) * (p.2 ^ (2 * n - m) * g p.2)) := by rw [hsum_vw]
      _ = ∑ m ∈ Finset.range (2 * n + 1), ∫ p : ℝ × ℝ,
            (Nat.choose (2 * n) m : ℝ) * ((p.1 ^ m * f p.1) * (p.2 ^ (2 * n - m) * g p.2)) :=
          rq_integral_finset_sum (Finset.range (2 * n + 1)) _ (fun m _ => hterm_int m)
      _ = ∑ m ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) m : ℝ) *
            ((∫ v : ℝ, v ^ m * f v) * (∫ w : ℝ, w ^ (2 * n - m) * g w)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hpair : (∫ p : ℝ × ℝ, (Nat.choose (2 * n) m : ℝ) * (p.1 ^ m * f p.1 * (p.2 ^ (2 * n - m) * g p.2))) =
              ∫ v : ℝ, ∫ w : ℝ, (Nat.choose (2 * n) m : ℝ) * ((v ^ m * f v) * (w ^ (2 * n - m) * g w)) :=
            MeasureTheory.integral_prod (fun p : ℝ × ℝ =>
              (Nat.choose (2 * n) m : ℝ) * (p.1 ^ m * f p.1 * (p.2 ^ (2 * n - m) * g p.2))) (hterm_int m)
          rw [hpair]
          have hmul : (∫ v : ℝ, ∫ w : ℝ, (Nat.choose (2 * n) m : ℝ) * ((v ^ m * f v) * (w ^ (2 * n - m) * g w))) =
              (Nat.choose (2 * n) m : ℝ) * ((∫ v : ℝ, v ^ m * f v) * ∫ w : ℝ, w ^ (2 * n - m) * g w) := by
            calc (∫ v : ℝ, ∫ w : ℝ, (Nat.choose (2 * n) m : ℝ) * ((v ^ m * f v) * (w ^ (2 * n - m) * g w)))
                = ∫ v : ℝ, ((Nat.choose (2 * n) m : ℝ) * (v ^ m * f v)) * ∫ w : ℝ, w ^ (2 * n - m) * g w := by
                  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
                  dsimp only; rw [← integral_const_mul]
                  refine integral_congr_ae (Eventually.of_forall fun w => by ring)
              _ = (∫ v : ℝ, (Nat.choose (2 * n) m : ℝ) * (v ^ m * f v)) * ∫ w : ℝ, w ^ (2 * n - m) * g w :=
                  integral_mul_const _ _
              _ = (Nat.choose (2 * n) m : ℝ) * ((∫ v : ℝ, v ^ m * f v) * ∫ w : ℝ, w ^ (2 * n - m) * g w) := by
                  rw [integral_const_mul, mul_assoc]
          exact hmul
  have h_half_sum : (∑ m ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) m : ℝ) *
        ((∫ v : ℝ, v ^ m * f v) * (∫ w : ℝ, w ^ (2 * n - m) * g w))) =
      4 * ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℝ) *
        ((∫ v in Set.Ioi (0 : ℝ), v ^ (2 * k) * f v) *
         (∫ w in Set.Ioi (0 : ℝ), w ^ (2 * (n - k)) * g w)) := by
    have hsplit_sum : (∑ m ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) m : ℝ) *
          ((∫ v : ℝ, v ^ m * f v) * (∫ w : ℝ, w ^ (2 * n - m) * g w))) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℝ) *
          ((∫ v : ℝ, v ^ (2 * k) * f v) * (∫ w : ℝ, w ^ (2 * (n - k)) * g w)) := by
      have hpad : ∑ m ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) m : ℝ) *
            ((∫ v : ℝ, v ^ m * f v) * (∫ w : ℝ, w ^ (2 * n - m) * g w)) =
          ∑ m ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n) m : ℝ) *
            ((∫ v : ℝ, v ^ m * f v) * (∫ w : ℝ, w ^ (2 * n - m) * g w)) := by
        conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by linarith), Nat.cast_zero, zero_mul, add_zero]
      rw [hpad, show 2 * n + 2 = 2 * (n + 1) by ring, sum_range_two_mul_split]
      have hodd0 : ∀ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k + 1) : ℝ) *
          ((∫ v : ℝ, v ^ (2 * k + 1) * f v) * (∫ w : ℝ, w ^ (2 * n - (2 * k + 1)) * g w)) = 0 := by
        intro k _
        have h0 : (∫ v : ℝ, v ^ (2 * k + 1) * f v) = 0 :=
          rq_integral_odd_real_eq_zero fun v => by rw [Odd.neg_pow ⟨k, rfl⟩, hf_ev v]; ring
        rw [h0, zero_mul, mul_zero]
      rw [Finset.sum_eq_zero hodd0, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show 2 * n - 2 * k = 2 * (n - k) by exact (Nat.mul_sub 2 n k).symm]
    rw [hsplit_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hv_int : Integrable (fun v : ℝ => v ^ (2 * k) * f v) :=
      (hf_abs (2 * k)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_mul, abs_pow])
    have hw_int : Integrable (fun w : ℝ => w ^ (2 * (n - k)) * g w) :=
      (hg_abs (2 * (n - k))).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_mul, abs_pow])
    rw [rq_integral_even_real_eq_two_Ioi hv_int (fun v => by rw [hf_ev v, pow_mul, neg_sq, ← pow_mul]),
      rq_integral_even_real_eq_two_Ioi hw_int (fun w => by rw [hg_ev w, pow_mul, neg_sq, ← pow_mul])]
    ring
  have hfull_eq : ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * dedekindQuadKernel D χZ .even0 u =
      dedekindQuadJensenGamma D χZ .even0 n := by
    rw [h_lhs_eq, h_fub, h_exp_bin, h_half_sum]
    unfold dedekindQuadJensenGamma jensenBinomConv xiPolyaJensenGamma charPolyaJensenGamma
    rw [show ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
        ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * (4 * ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℝ) *
          ((∫ v in Set.Ioi (0 : ℝ), v ^ (2 * k) * f v) *
           (∫ w in Set.Ioi (0 : ℝ), w ^ (2 * (n - k)) * g w))))) =
        ∑ k ∈ Finset.range (n + 1), ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
          ((Nat.choose (2 * n) (2 * k) : ℝ) *
            ((∫ v in Set.Ioi (0 : ℝ), v ^ (2 * k) * f v) *
             (∫ w in Set.Ioi (0 : ℝ), w ^ (2 * (n - k)) * g w))) by
      rw [← Finset.mul_sum]; ring]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac := rq_factorial_choose_even_identity hk_le
    dsimp only [f, g]
    have hk0 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have h2k0 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
    have hs0 : (Nat.factorial (n - k) : ℝ) ≠ 0 := by positivity
    have h2s0 : (Nat.factorial (2 * (n - k)) : ℝ) ≠ 0 := by positivity
    calc ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
          ((Nat.choose (2 * n) (2 * k) : ℝ) *
            ((∫ v in Set.Ioi (0 : ℝ), v ^ (2 * k) * polyaKernelPhi v) *
             (∫ w in Set.Ioi (0 : ℝ), w ^ (2 * (n - k)) * charPolyaKernel D χZ .even0 w)))
        = (((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * (Nat.choose (2 * n) (2 * k) : ℝ) *
            ((Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ)) *
            ((Nat.factorial (2 * (n - k)) : ℝ) / (Nat.factorial (n - k) : ℝ))) *
          (((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
            ∫ v in Set.Ioi (0 : ℝ), v ^ (2 * k) * polyaKernelPhi v) *
          (((Nat.factorial (n - k) : ℝ) / (Nat.factorial (2 * (n - k)) : ℝ)) *
            ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * (n - k)) * charPolyaKernel D χZ .even0 w) := by
          field_simp [hk0, h2k0, hs0, h2s0]
      _ = (Nat.choose n k : ℝ) *
          (((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
            ∫ v in Set.Ioi (0 : ℝ), v ^ (2 * k) * polyaKernelPhi v) *
          (((Nat.factorial (n - k) : ℝ) / (Nat.factorial (2 * (n - k)) : ℝ)) *
            ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * (n - k)) * charPolyaKernel D χZ .even0 w) := by rw [hfac]
  have hscale := half_scale_even_moment_eq (dedekindQuadKernel D χZ .even0) n
  have hhalf_def : (fun w : ℝ => w ^ (2 * n) * dedekindQuadKernel D χZ .even0 (2 * w)) =
      fun w : ℝ => w ^ (2 * n) * realQuadDedekindHalfKernel D χZ w := rfl
  rw [hhalf_def] at hscale
  rw [← hfull_eq, hscale]; ring

-- ============================================================================
-- SECTION 2: UNIVERSAL REAL & ALL-QUADRATIC DEDEKIND ALL-DEGREE GORZ
-- ============================================================================

/-- **Universal Real-Quadratic Dedekind `ζ_{ℚ(√d)}` All-Degree GORZ Theorem (`GRH25.3.2`):**
    For **EVERY** conductor `D ≥ 2`, **EVERY** even primitive real quadratic Dirichlet character
    `(χ, χZ)` (`χ.Even`, `χ⁻¹ = χ`, `χ.rootNumber = 1`, `IsRealCharLift D χ χZ`), and **EVERY**
    degree `d ≥ 1`, there exists `N₀ : ℕ` such that `jensenPoly (dedekindQuadJensenGamma D χZ .even0) d n`
    is hyperbolic (`All zeros real`) for ALL `n ≥ N₀`! -/
theorem universal_real_quad_dedekind_all_deg_gorz {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (heven : χ.Even) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    ∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ .even0) d n) := by
  have ⟨hu₀, hc_lo, hC1, hChi, hcont_pre, hpos_tail, hd1_tail, hd2_tail, hL1_np_tail,
      hL2_lo_tail, hL1_hi_tail, hL2_hi_tail, hseam_lo, hseam_hi⟩ :=
    realQuadDedekindHalfKernel_tail_engine_hypotheses hD2 hlift
  have hgorz := tail_logConcave_expCurvature_kernel_gorz hu₀ hc_lo hC1 hChi hcont_pre hpos_tail
    hd1_tail hd2_tail hL1_np_tail hL2_lo_tail hL1_hi_tail hL2_hi_tail hseam_lo hseam_hi
  intro d hd
  obtain ⟨N₀, hN₀⟩ := hgorz d hd
  refine ⟨N₀, fun n hn => ?_⟩
  exact jensenPoly_hyperbolic_of_geom_scale (c := 2) (lam := 4) (by norm_num) (by norm_num)
    (dedekindQuadJensenGamma_even_eq_halfKernel_moments hD2 hprim heven hinv hroot hlift)
    (hN₀ n hn)

/-- **Universal ALL-Quadratic Dedekind `ζ_{ℚ(√d)}` All-Degree GORZ Theorem (`GRH25.3.3`):**
    Unifies real (`χ.Even`, `.even0`) AND imaginary (`χ.Odd`, `.odd1`) quadratic number fields
    into ONE branchless theorem covering EVERY conductor `D ≥ 2`, EVERY primitive real character
    `(χ, χZ)` (`χ⁻¹ = χ`, `χ.rootNumber = 1`), and EVERY degree `d ≥ 1`! -/
theorem universal_all_quadratic_dedekind_all_deg_gorz {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    ∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ ε) d n) := by
  intro ε d hd
  rcases χ.even_or_odd with heven | hodd
  · simp only [ε, heven, ↓reduceIte]
    exact universal_real_quad_dedekind_all_deg_gorz hD2 hprim heven hinv hroot hlift d hd
  · have hnot : ¬χ.Even := hodd.not_even
    simp only [ε, hnot, ↓reduceIte]
    exact universal_imaginary_quad_dedekind_all_deg_gorz hD2 hprim hodd hinv hroot hlift d hd

-- ============================================================================
-- SECTION 3: 10 CERTIFIED QUADRATIC FIELDS + INERT `d = +53` GORZ CHAMPION
-- ============================================================================

private theorem gorz_and_rh_grh_of_cert {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hcert : CertifiedNoSiegelZero D χ χZ) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ ε) d n)) ∧
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ ε) d 0)) →
      RiemannHypothesisTarget ∧
      (∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2)) :=
  ⟨universal_all_quadratic_dedekind_all_deg_gorz hD2 hcert.1 hcert.2.1 hcert.2.2.1 hcert.2.2.2.1,
    (dedekindQuad_polya_bridge_and_jensen_rh_grh hD2 hcert).2.2⟩

private theorem gorz_even_of_cert {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hcert : CertifiedNoSiegelZero D χ χZ) (hev : χ.Even) :
    ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀,
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ .even0) d n) := by
  have h := (gorz_and_rh_grh_of_cert hD2 hcert).1
  simpa only [hev, ↓reduceIte] using h

private theorem d53_inert_gorz_package :
    letI := fact_prime53
    realParityTheta 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0 1 < 0 ∧
    ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀,
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0) d n) := by
  have := fact_prime53
  have h53_props := oddPrimeQuadCharC_primitive_and_lift 53 (by norm_num)
  have h53_ev := h53_props.2.2.1 (by norm_num)
  have h53_neg : realParityTheta 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0 1 < 0 :=
    certified_tierA_abel_four_and_even_guard10b_53.2.2.2.2
  have h53_root : (oddPrimeQuadCharC 53).rootNumber = 1 := by
    have hbr1 := (realParityTheta_bridge_and_oddThetaAntideriv_ftc (by norm_num : 2 ≤ 53) h53_props.2.2.2.2).1 zero_lt_one
    have hker_eq : complexParityThetaKernel 53 (oddPrimeQuadCharC 53) 1 =
        parityThetaKernel 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0 1 := by
      unfold complexParityThetaKernel parityThetaKernel
      simp only [h53_ev, ↓reduceIte]
      exact tsum_congr fun n => by rw [h53_props.2.2.2.2.1 n]
    exact (complexParityThetaKernel_feq_and_rootNumber_norm h53_props.1).2.2.2.2 h53_props.2.1
      (by rw [hker_eq]; simp only [h53_ev, ↓reduceIte] at hbr1; rw [hbr1]; exact Complex.ofReal_ne_zero.mpr h53_neg.ne)
  exact ⟨h53_neg, universal_real_quad_dedekind_all_deg_gorz (by norm_num) h53_props.1 h53_ev
    h53_props.2.1 h53_root h53_props.2.2.2.2⟩

/-- **Flagship Unconditional All-Quadratic Dedekind GORZ + `RH ∧ GRH` Witness Suite (`GRH25.3.4`):**
    Simultaneously proves unconditional all-degree GORZ AND exact Row-0 `RH ∧ GRH(χ)` bridges for
    10 certified quadratic fields (`d ∈ {-3, -4, -7, -8, -11, +5, +8, +12, +13, +17}`), PLUS
    proves ALL-degree GORZ unconditionally for the inert `RH-GUARD-10b` witness `d = +53`. -/
theorem flagship_all_quadratic_dedekind_gorz_and_rh_grh :
    letI := fact_prime3; letI := fact_prime5; letI := fact_prime7; letI := fact_prime11
    letI := fact_prime13; letI := fact_prime17; letI := fact_prime53
    (let ε := if (oddPrimeQuadCharC 3).Even then CharParity.even0 else .odd1
     ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 3 (fun n => quadraticChar (ZMod 3) (n : ZMod 3)) ε) d n)) ∧
    (let ε := if char4C.Even then CharParity.even0 else .odd1
     ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 4 (fun n => ZMod.χ₄ (n : ZMod 4)) ε) d n)) ∧
    (let ε := if (oddPrimeQuadCharC 7).Even then CharParity.even0 else .odd1
     ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 7 (fun n => quadraticChar (ZMod 7) (n : ZMod 7)) ε) d n)) ∧
    (let ε := if char8OddC.Even then CharParity.even0 else .odd1
     ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 8 (fun n => ZMod.χ₈' (n : ZMod 8)) ε) d n)) ∧
    (let ε := if (oddPrimeQuadCharC 11).Even then CharParity.even0 else .odd1
     ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 11 (fun n => quadraticChar (ZMod 11) (n : ZMod 11)) ε) d n)) ∧
    (∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 5 (fun n => quadraticChar (ZMod 5) (n : ZMod 5)) .even0) d n)) ∧
    (∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 8 (fun n => ZMod.χ₈ (n : ZMod 8)) .even0) d n)) ∧
    (∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 12 chi12Z .even0) d n)) ∧
    (∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 13 (fun n => quadraticChar (ZMod 13) (n : ZMod 13)) .even0) d n)) ∧
    (∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 17 (fun n => quadraticChar (ZMod 17) (n : ZMod 17)) .even0) d n)) ∧
    ((∀ d ≥ 1, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 5 (fun n => quadraticChar (ZMod 5) (n : ZMod 5)) .even0) d 0)) →
      RiemannHypothesisTarget ∧
      (∀ s : ℂ, DirichletCharacter.LFunction (oddPrimeQuadCharC 5) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2)) ∧
    (realParityTheta 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0 1 < 0 ∧
     ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0) d n)) := by
  have := fact_prime3; have := fact_prime5; have := fact_prime7; have := fact_prime11
  have := fact_prime13; have := fact_prime17; have := fact_prime53
  have hA := certified_tierA_seven_fundamental_discriminants
  have hB := certified_extra_tierA_eight_fundamental_discriminants
  have h12 := certified_noSiegelZero_d12
  have h5_ev := (oddPrimeQuadCharC_primitive_and_lift 5 (by norm_num)).2.2.1 (by norm_num)
  have h8_ev : char8EvenC.Even := (char4_char8_primitive_and_lifts).2.1.2.2.1
  have h12_ev : char12EvenC.Even := char12EvenC_primitive_and_lift.2.2.1
  have h13_ev := (oddPrimeQuadCharC_primitive_and_lift 13 (by norm_num)).2.2.1 (by norm_num)
  have h17_ev := (oddPrimeQuadCharC_primitive_and_lift 17 (by norm_num)).2.2.1 (by norm_num)
  have h5_rh : (∀ d ≥ 1, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 5 (fun n => quadraticChar (ZMod 5) (n : ZMod 5)) .even0) d 0)) →
      RiemannHypothesisTarget ∧
      (∀ s : ℂ, DirichletCharacter.LFunction (oddPrimeQuadCharC 5) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) := by
    simpa only [h5_ev, ↓reduceIte] using (gorz_and_rh_grh_of_cert (by norm_num) hA.2.2.2.2.2.1).2
  exact ⟨(gorz_and_rh_grh_of_cert (by norm_num) hA.1).1,
    (gorz_and_rh_grh_of_cert (by norm_num) hA.2.1).1,
    (gorz_and_rh_grh_of_cert (by norm_num) hA.2.2.1).1,
    (gorz_and_rh_grh_of_cert (by norm_num) hA.2.2.2.1).1,
    (gorz_and_rh_grh_of_cert (by norm_num) hA.2.2.2.2.1).1,
    gorz_even_of_cert (by norm_num) hA.2.2.2.2.2.1 h5_ev,
    gorz_even_of_cert (by norm_num) hA.2.2.2.2.2.2 h8_ev,
    gorz_even_of_cert (by norm_num) h12 h12_ev,
    gorz_even_of_cert (by norm_num) hB.1 h13_ev,
    gorz_even_of_cert (by norm_num) hB.2.1 h17_ev,
    h5_rh,
    d53_inert_gorz_package⟩

-- ============================================================================
-- SECTION 4: COUNTERCASE-PROVES-FORWARD-CASE & `#140/#141/#148/GRH6/GRH8` BRIDGE
-- ============================================================================

/-- **Countercase-Proves-Forward-Case & `#141` Spectral Isomorphism (`GRH25.3.5`):**
    Any strict Turán violation `γ (n + 1) ^ 2 < γ n * γ (n + 2)` (with `γ (n + 2) ≠ 0`) forces
    non-hyperbolicity `¬IsHyperbolicRealPoly (jensenPoly γ 2 n)` — precisely what happens when
    an off-line zero quartet `(1 - 1.5 Z + 1.5625 Z^2)` is injected into `d = -8` moments.
    Equivalently, eliminating all such countercases forces degree-2 hyperbolicity everywhere,
    while `#141` maps critical-line zeros `(z.re = 0 ∧ z.im ≠ 0)` bijectively onto the
    spectral absorber interval `((spectralAbsorberA z).im = 0 ∧ 1 / 4 < (spectralAbsorberA z).re)`. -/
theorem turan_violation_countercase_breaks_deg2_hyperbolic {γ : ℕ → ℝ} {n : ℕ}
    (h_lead : γ (n + 2) ≠ 0) (hviol : γ (n + 1) ^ 2 < γ n * γ (n + 2)) (z : ℂ) :
    ¬IsHyperbolicRealPoly (jensenPoly γ 2 n) ∧
    (((spectralAbsorberA z).im = 0 ∧ 1 / 4 < (spectralAbsorberA z).re) ↔ (z.re = 0 ∧ z.im ≠ 0)) := by
  refine ⟨?_, spectralAbsorberA_critical_line_isomorphism z⟩
  intro hhyp
  have ht := (jensenPoly_deg2_hyperbolic_iff_turan h_lead).mp hhyp
  linarith

/-- **Integrated Lane-G3 Spectral Absorber & `GRH8` Three-Way Parity Bridge (`GRH25.3.6`):**
    Collects together:
    1. Universal ALL-quadratic Dedekind GORZ (`universal_all_quadratic_dedekind_all_deg_gorz`),
    2. Infinite 2-parameter hyperbolic-Gaussian Turán hyperbolicity (`∀ c > 0, ∀ a ≥ 0`),
    3. Universal Dirichlet uniform tail `L''' ≤ 0` (`∀ D ≥ 2`, `2 ≤ charXVar D u`),
    4. `#140` signed-pseudosquare wheel (`neg_rough_pseudosquare_mod_six_eq_five`,
       `mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four`),
    5. `#141` Gauss-RSC absorber (`gaussIntToComplex_mkNegPseudoPrimeRSC`,
       `spectral_absorber_neg_real_iff_pure_imag_root`),
    6. `#148` & `GRH6` bilateral quarter-turn flattening (`bisected_anchor_dft_orthogonality`,
       `native_omega_v4_grh_bilateral_bridge`, `quarterTurn_bilateral_euler_and_logDeriv_identities`), and
    7. `GRH8` three-way even-depth `SignedRootSquareFiber` dipole split (`psiChi_exact_three_way_even_depth_split`). -/
theorem dedekind_spectral_absorber_and_grh8_bridge :
    (∀ (D : ℕ) [NeZero D], 2 ≤ D → ∀ (χ : DirichletCharacter ℂ D) (χZ : ℤ → ℤ),
      χ.IsPrimitive → χ⁻¹ = χ → χ.rootNumber = 1 → IsRealCharLift D χ χZ →
      ∀ d ≥ 1, ∃ N₀, ∀ n ≥ N₀,
        IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ (if χ.Even then .even0 else .odd1)) d n)) ∧
    (∀ {c a : ℝ}, 0 < c → 0 ≤ a → ∀ n : ℕ,
      let Φ := coshGaussKernel c a
      let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
      0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)) ∧
    (∀ (D : ℕ) [NeZero D], 2 ≤ D → ∀ (χ : DirichletCharacter ℂ D) (χZ : ℤ → ℤ),
      IsRealCharLift D χ χZ → ∀ ε : CharParity, ∀ {u : ℝ}, 2 ≤ charXVar D u →
      iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u ≤ 0) ∧
    (∀ T : ℕ, T % 2 ≠ 0 → T % 3 ≠ 0 → (-((T * T : ℕ) : ℤ)) % 6 = 5) ∧
    (∀ E : ℤ, E % 6 = 4 → (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card = 8) ∧
    (∀ T : ℕ, ∀ orientPos : Bool,
      gaussIntToComplex (evalGaussRSC (mkNegPseudoPrimeRSC T orientPos)) = -((T * T : ℕ) : ℂ)) ∧
    (∀ z : ℂ, ((z * z).im = 0 ∧ (z * z).re < 0) ↔ (z.re = 0 ∧ z.im ≠ 0)) ∧
    (∀ (A d : ℕ), 2 ≤ d → d ∣ A →
      let w : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))
      w ^ A = 1 ∧ w ≠ 1 ∧ Finset.sum (Finset.range A) (fun m => w ^ m) = 0) ∧
    (∀ (LambdaChi LambdaBar : ℂ → ℂ) (W Wbar z : ℂ),
      W * Wbar = 1 → (∀ s : ℂ, LambdaChi (-s) = W * LambdaBar s) →
      (∀ s : ℂ, LambdaBar (-s) = Wbar * LambdaChi s) →
      LambdaChi (-z) * LambdaBar (-z) = LambdaChi z * LambdaBar z) ∧
    (∀ zp : ℂ, ‖zp‖ < 1 →
      ((Complex.I * zp) / (1 - Complex.I * zp) + (-Complex.I * zp) / (1 + Complex.I * zp)) / 2 =
        2 * (zp ^ 4 / (1 - zp ^ 4)) - zp ^ 2 / (1 - zp ^ 2)) ∧
    (∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ),
      psiChi χ x = thetaDepthOneChi χ x -
        (∑ T ∈ Finset.Icc 1 (Nat.sqrt x),
          (((SignedRootSquareFiber.mk T 1 (-1) (Or.inl rfl) (Or.inr rfl)).q2Sign : ℂ) *
            (χ ^ 2) (T : ZMod q) * (singleSourceVonMangoldtR T : ℂ))) +
        oddDepthGeThreeChi χ x) :=
  ⟨fun _ _ hD2 _ _ hprim hinv hroot hlift d hd =>
      universal_all_quadratic_dedekind_all_deg_gorz hD2 hprim hinv hroot hlift d hd,
    fun hc ha n => cosh_gaussian_infinite_family_all_n_turan hc ha n,
    fun _ _ hD2 _ _ hlift ε _ hxu => (dirichlet_uniform_tail_logDeriv3_nonpos hD2 hlift ε hxu).2.2.2,
    fun T h2 h3 => neg_rough_pseudosquare_mod_six_eq_five T h2 h3,
    fun E hE => mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four E hE,
    fun T b => gaussIntToComplex_mkNegPseudoPrimeRSC T b,
    fun z => spectral_absorber_neg_real_iff_pure_imag_root z,
    fun _ _ hd2 hdvd => bisected_anchor_dft_orthogonality hd2 hdvd,
    fun LambdaChi LambdaBar W Wbar z hu h1 h2 =>
      (native_omega_v4_grh_bilateral_bridge LambdaChi LambdaBar W Wbar z hu h1 h2).1,
    fun zp hz => (quarterTurn_bilateral_euler_and_logDeriv_identities zp hz).2.2.1,
    fun χ x => (psiChi_exact_three_way_even_depth_split χ x).2.1⟩

end

#print axioms dedekindQuadJensenGamma_even_eq_halfKernel_moments
#print axioms universal_real_quad_dedekind_all_deg_gorz
#print axioms universal_all_quadratic_dedekind_all_deg_gorz
#print axioms flagship_all_quadratic_dedekind_gorz_and_rh_grh
#print axioms turan_violation_countercase_breaks_deg2_hyperbolic
#print axioms dedekind_spectral_absorber_and_grh8_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindAllDegGORZAndTuranFamilyTheorem
