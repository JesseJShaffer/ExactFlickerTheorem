module

public import RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
public import RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindAllDegGORZTheorem

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
open ExactFlickerTheorem.RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants

@[expose] public section

/-!
# `GRH22c.2b` — Universal All-Degree GORZ for ALL Imaginary Quadratic Dedekind Zeta Functions `ζ_{ℚ(√-D)}`

Closes the Dedekind quadratic-field Langlands–Selberg track unconditionally for **EVERY** odd
primitive real Dirichlet character lift `(D, χ, χZ)` (`D ≥ 2`, `χ.IsPrimitive`, `χ.Odd`, `χ⁻¹ = χ`,
`χ.rootNumber = 1`, `IsRealCharLift D χ χZ`):
1. **Pure-Real Binomial Convolution Moment Match (`dedekindQuadJensenGamma_eq_expKernel_moments`)**.
2. **Universal All-Degree GORZ (`universal_imaginary_quad_dedekind_all_deg_gorz`)**.
3. **5 Flagship Tier-A Imaginary Quadratic Fields (`five_flagship_imaginary_quad_dedekind_all_deg_gorz_and_rh_grh`)**:
   `ℚ(√-3)`, `ℚ(i)` (`d = -4`), `ℚ(√-7)`, `ℚ(√-8)` (`RH-GUARD-13`), and `ℚ(√-11)`.
-/

-- ============================================================================
-- SECTION 1: PURE-REAL BINOMIAL CONVOLUTION MOMENT MATCH
-- ============================================================================

private theorem integral_odd_real_eq_zero {h : ℝ → ℝ} (hodd : ∀ x : ℝ, h (-x) = -h x) :
    (∫ x : ℝ, h x) = 0 := by
  have hneg : (∫ x : ℝ, h (-x)) = ∫ x : ℝ, h x :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding h
  rw [show (fun x : ℝ => h (-x)) = fun x : ℝ => -h x from funext hodd, integral_neg] at hneg
  linarith

private theorem integral_even_real_eq_two_Ioi {h : ℝ → ℝ} (hh : Integrable h)
    (heven : ∀ x : ℝ, h (-x) = h x) :
    (∫ x : ℝ, h x) = 2 * ∫ x in Set.Ioi (0 : ℝ), h x := by
  have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun ⟨x, hx, hy⟩ => by linarith, fun hy => ⟨-y, by linarith, by ring⟩⟩
  have hneg_io : (∫ x in Set.Iio (0 : ℝ), h x) = ∫ x in Set.Ioi (0 : ℝ), h x := by
    have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
      (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ)) (g := h)
      measurableSet_Ioi (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) (fun _ _ _ _ hxy => by linarith)
    rw [himg] at h1; rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [abs_neg, abs_one, one_smul, heven x]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hh.integrableOn hh.integrableOn,
    integral_Iic_eq_integral_Iio, hneg_io]; ring

private theorem integral_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x => ∑ i ∈ s, F i x) μ ∧ (∫ x, ∑ i ∈ s, F i x ∂μ) = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : Integrable (F a) μ := hF a (Finset.mem_insert_self a t)
    have ht := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x :=
      funext fun x => Finset.sum_insert hat
    rw [hsum, Finset.sum_insert hat, integral_add ha ht.1, ht.2]
    exact ⟨ha.add ht.1, rfl⟩

private theorem sum_range_two_mul_add_one_of_odd_zero (n : ℕ) (F : ℕ → ℝ)
    (hodd : ∀ j : ℕ, Odd j → F j = 0) :
    (∑ j ∈ Finset.range (2 * n + 1), F j) = ∑ k ∈ Finset.range (n + 1), F (2 * k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      hodd (2 * m + 1) ⟨m, rfl⟩, add_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    exact (Finset.sum_range_succ (fun k => F (2 * k)) (m + 1)).symm

private theorem factorial_choose_even_identity {n k : ℕ} (hk : k ≤ n) :
    ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * (Nat.choose (2 * n) (2 * k) : ℝ) =
      (Nat.choose n k : ℝ) * ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
        ((Nat.factorial (n - k) : ℝ) / (Nat.factorial (2 * (n - k)) : ℝ)) := by
  have h1 : (Nat.choose (2 * n) (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) *
      (Nat.factorial (2 * (n - k)) : ℝ) = (Nat.factorial (2 * n) : ℝ) := by
    have hsub : 2 * n - 2 * k = 2 * (n - k) := by lia
    exact_mod_cast (by rw [← hsub]; exact Nat.choose_mul_factorial_mul_factorial (by lia : 2 * k ≤ 2 * n))
  have h2 : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
      (Nat.factorial n : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (n - k)))]
  linear_combination (Nat.factorial n : ℝ) * h1 - (Nat.factorial (2 * n) : ℝ) * h2

private theorem abs_add_pow_le_two_pow (v w : ℝ) (m : ℕ) :
    |(v + w) ^ m| ≤ (2 : ℝ) ^ m * (|v| ^ m + |w| ^ m) := by
  rw [abs_pow]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (show |v + w| ≤ 2 * max |v| |w| by
    linarith [abs_add_le v w, le_max_left |v| |w|, le_max_right |v| |w|]) m
  rw [mul_pow] at h2
  have h3 : (max |v| |w|) ^ m ≤ |v| ^ m + |w| ^ m := by
    rcases le_total |v| |w| with hle | hle
    · rw [max_eq_right hle]; linarith [pow_nonneg (abs_nonneg v) m]
    · rw [max_eq_left hle]; linarith [pow_nonneg (abs_nonneg w) m]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- **`GRH22c.2b.1` (Pure-Real Binomial Convolution Moment Match):**
    For EVERY odd primitive real Dirichlet character lift `(D, χ, χZ)` and EVERY `n : ℕ`:
      `dedekindQuadJensenGamma D χZ .odd1 n = (n! / (2n)!) * ∫_{u > 0} u^{2n} dedekindQuadExpKernel D χZ u du`. -/
theorem dedekindQuadJensenGamma_eq_expKernel_moments {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (n : ℕ) :
    dedekindQuadJensenGamma D χZ .odd1 n =
      ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * dedekindQuadExpKernel D χZ u := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  let f : ℝ → ℝ := polyaKernelPhi
  let g : ℝ → ℝ := charPolyaKernel D χZ .odd1
  have hf_ev : ∀ v : ℝ, f (-v) = f v := polyaKernelPhi_pos_even_and_zero_derivs.1
  have hf_pos : ∀ v : ℝ, 0 < f v := polyaKernelPhi_pos_even_and_zero_derivs.2.1
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun v => (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 v).continuousAt
  have hch_br := charPolyaKernel_odd_bridge_and_even hD2 hprim hodd hinv hroot hlift
  have hg_ev : ∀ w : ℝ, g (-w) = g w := hch_br.2
  have hlog_th := complexCharLogTheta_feq_and_bound hD2 hprim
  have hg_re : ∀ w : ℝ, g w = 2 * (complexCharLogTheta D χ w).re := fun w => by
    have h := congrArg Complex.re (hch_br.1 w); simpa using h
  have hg_cont : Continuous g := by
    rw [show g = fun w => 2 * (complexCharLogTheta D χ w).re from funext hg_re]
    exact continuous_const.mul (Complex.continuous_re.comp hlog_th.2.2.1)
  have hf_int_abs : ∀ m : ℕ, Integrable (fun v : ℝ => |v| ^ m * |f v|) := fun m => by
    have hioi : IntegrableOn (fun v : ℝ => |v| ^ m * |f v|) (Set.Ioi 0) :=
      ((polyaKernelPhi_integrable_and_tendsto m).1).congr_fun (fun v hv => by
        rw [abs_of_pos (Set.mem_Ioi.mp hv), abs_of_pos (hf_pos v)]) measurableSet_Ioi
    have hiio : IntegrableOn (fun v : ℝ => |v| ^ m * |f v|) (Set.Iio 0) := by
      have h1 : IntegrableOn (fun v : ℝ => |-v| ^ m * |f (-v)|) (Set.Ioi 0) :=
        hioi.congr_fun (fun v _ => by rw [abs_neg, hf_ev v]) measurableSet_Ioi
      have himg : (fun v : ℝ => -v) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext v; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Iio (0 : ℝ)) (f := fun v : ℝ => |v| ^ m * |f v|)
      rw [himg] at hmp; exact hmp.mp h1
    have hzero : IntegrableOn (fun v : ℝ => |v| ^ m * |f v|) ({0} : Set ℝ) := by
      rw [IntegrableOn, Measure.restrict_eq_zero.mpr Real.volume_singleton]; exact integrable_zero_measure
    have hiic : IntegrableOn (fun v : ℝ => |v| ^ m * |f v|) (Set.Iic 0) := by
      rw [show Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} by ext x; simp [le_iff_lt_or_eq]]
      exact hiio.union hzero
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hiic.union hioi
  have hg_int_abs : ∀ m : ℕ, Integrable (fun w : ℝ => |w| ^ m * |g w|) := fun m => by
    obtain ⟨C, hC, hCbd⟩ := hlog_th.2.2.2
    obtain ⟨M, _, hM⟩ := double_exp_dom_exp (c := Real.pi / (2 * (D : ℝ))) (by positivity) (3 / 2 : ℝ)
    have hdom : Integrable (fun w : ℝ => (2 * C * M) * (|w| ^ m * Real.exp (-|w|))) := by
      simpa using (integrable_and_integral_abs_pow_exp_neg m zero_lt_one).2.2.1.const_mul (2 * C * M)
    refine hdom.mono' ((continuous_abs.pow m).mul hg_cont.abs).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hgw : |g w| ≤ 2 * C * M * Real.exp (-|w|) := by
      rw [hg_re w, abs_mul, abs_of_pos two_pos]
      calc 2 * |(complexCharLogTheta D χ w).re|
          ≤ 2 * (C * Real.exp ((3 / 2 : ℝ) * |w| - Real.pi / (2 * (D : ℝ)) * Real.exp (2 * |w|))) :=
            mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hCbd w)) (by norm_num)
        _ ≤ 2 * (C * (M * Real.exp (-|w|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM |w| (abs_nonneg w)) hC) (by norm_num)
        _ = 2 * C * M * Real.exp (-|w|) := by ring
    calc |w| ^ m * |g w| ≤ |w| ^ m * (2 * C * M * Real.exp (-|w|)) :=
          mul_le_mul_of_nonneg_left hgw (pow_nonneg (abs_nonneg w) m)
      _ = 2 * C * M * (|w| ^ m * Real.exp (-|w|)) := by ring
  have hf_int_pow : ∀ m : ℕ, Integrable (fun v : ℝ => v ^ m * f v) := fun m =>
    (hf_int_abs m).mono' ((continuous_pow m).mul hf_cont).aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_mul, abs_pow])
  have hg_int_pow : ∀ m : ℕ, Integrable (fun w : ℝ => w ^ m * g w) := fun m =>
    (hg_int_abs m).mono' ((continuous_pow m).mul hg_cont).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_mul, abs_pow])
  have hprod_vw : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ (2 * n) * (f p.1 * g p.2)) (volume.prod volume) := by
    have hf0 : Integrable (fun v : ℝ => |f v|) := by simpa using hf_int_abs 0
    have hg0 : Integrable (fun w : ℝ => |g w|) := by simpa using hg_int_abs 0
    refine (((hf_int_abs (2 * n)).mul_prod hg0 |>.add (hf0.mul_prod (hg_int_abs (2 * n)))).const_mul ((2 : ℝ) ^ (2 * n))).mono'
      ((((continuous_fst.add continuous_snd).pow (2 * n)).mul
        ((hf_cont.comp continuous_fst).mul (hg_cont.comp continuous_snd)))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |(p.1 + p.2) ^ (2 * n)| * (|f p.1| * |g p.2|)
        ≤ ((2 : ℝ) ^ (2 * n) * (|p.1| ^ (2 * n) + |p.2| ^ (2 * n))) * (|f p.1| * |g p.2|) :=
          mul_le_mul_of_nonneg_right (abs_add_pow_le_two_pow p.1 p.2 (2 * n)) (by positivity)
      _ = (2 : ℝ) ^ (2 * n) * ((|p.1| ^ (2 * n) * |f p.1|) * |g p.2| + |f p.1| * (|p.2| ^ (2 * n) * |g p.2|)) := by ring
  have hprod_uv : Integrable (fun p : ℝ × ℝ => p.1 ^ (2 * n) * (f p.2 * g (p.1 - p.2))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 ^ (2 * n) * (f p.2 * g (p.1 - p.2))) (volume.prod volume) :=
      ((continuous_fst.pow (2 * n)).mul
        ((hf_cont.comp continuous_snd).mul (hg_cont.comp (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    have hvw_slices := (MeasureTheory.integrable_prod_iff hprod_vw.aestronglyMeasurable).mp hprod_vw
    refine ⟨hvw_slices.1.mono fun v hv => (hv.comp_sub_right v).congr
      (Eventually.of_forall fun u => by dsimp only; ring_nf), ?_⟩
    refine hvw_slices.2.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ => ‖u ^ (2 * n) * (f v * g (u - v))‖) v]
    exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [add_sub_cancel_right, add_comm w v])
  have hker_eq := dedekindQuadKernel_odd_eq_exp_and_cont hD2 hprim hodd hinv hroot hlift
  have hker_int : Integrable (fun u : ℝ => u ^ (2 * n) * dedekindQuadExpKernel D χZ u) := by
    refine ((hprod_uv.integral_prod_left).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun u => ?_)
    dsimp only; rw [← hker_eq.1 u]; unfold dedekindQuadKernel; dsimp only [f, g]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  have hIoi_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * dedekindQuadExpKernel D χZ u) =
      (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, (p.1 + p.2) ^ (2 * n) * (f p.1 * g p.2) ∂(volume.prod volume) := by
    have h2 := integral_even_real_eq_two_Ioi hker_int fun u => by rw [hker_eq.2.1 u, Even.neg_pow (even_two_mul n)]
    have hreal_u : (∫ u : ℝ, u ^ (2 * n) * dedekindQuadExpKernel D χZ u) =
        (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, (p.1 + p.2) ^ (2 * n) * (f p.1 * g p.2) ∂(volume.prod volume) := by
      have hrew : (∫ u : ℝ, u ^ (2 * n) * dedekindQuadExpKernel D χZ u) =
          (1 / 2 : ℝ) * ∫ u : ℝ, ∫ v : ℝ, u ^ (2 * n) * (f v * g (u - v)) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only; rw [← hker_eq.1 u]; unfold dedekindQuadKernel; dsimp only [f, g]
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun v => by ring)
      rw [hrew, MeasureTheory.integral_integral_swap hprod_uv, MeasureTheory.integral_prod _ hprod_vw]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ => u ^ (2 * n) * (f v * g (u - v))) v]
      exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [add_sub_cancel_right, add_comm w v])
    linarith
  have hbinom_int : (∫ p : ℝ × ℝ, (p.1 + p.2) ^ (2 * n) * (f p.1 * g p.2) ∂(volume.prod volume)) =
      ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) *
        (∫ v : ℝ, v ^ j * f v) * (∫ w : ℝ, w ^ (2 * n - j) * g w) := by
    have hexp : (fun p : ℝ × ℝ => (p.1 + p.2) ^ (2 * n) * (f p.1 * g p.2)) =
        fun p : ℝ × ℝ => ∑ j ∈ Finset.range (2 * n + 1),
          (Nat.choose (2 * n) j : ℝ) * ((p.1 ^ j * f p.1) * (p.2 ^ (2 * n - j) * g p.2)) :=
      funext fun p => by rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, (integral_finset_sum_real (Finset.range (2 * n + 1)) _
      fun j _ => ((hf_int_pow j).mul_prod (hg_int_pow (2 * n - j))).const_mul _).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, MeasureTheory.integral_prod_mul (f := fun v : ℝ => v ^ j * f v)
      (g := fun w : ℝ => w ^ (2 * n - j) * g w), mul_assoc]
  have hodd_zero : ∀ j : ℕ, Odd j → (Nat.choose (2 * n) j : ℝ) *
      (∫ v : ℝ, v ^ j * f v) * (∫ w : ℝ, w ^ (2 * n - j) * g w) = 0 := fun j hj => by
    rw [integral_odd_real_eq_zero fun v => by rw [Odd.neg_pow hj, hf_ev v]; ring, mul_zero, zero_mul]
  rw [hIoi_eq, hbinom_int, sum_range_two_mul_add_one_of_odd_zero n _ hodd_zero, Finset.mul_sum, Finset.mul_sum]
  unfold dedekindQuadJensenGamma jensenBinomConv xiPolyaJensenGamma xiPolyaMoments charPolyaJensenGamma
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfv := integral_even_real_eq_two_Ioi (hf_int_pow (2 * k)) (fun v => by rw [Even.neg_pow (even_two_mul k), hf_ev v])
  have hgw := integral_even_real_eq_two_Ioi (hg_int_pow (2 * (n - k))) (fun w => by rw [Even.neg_pow (even_two_mul (n - k)), hg_ev w])
  rw [show 2 * n - 2 * k = 2 * (n - k) by lia, hfv, hgw]; dsimp only [f, g]
  linear_combination ((∫ v in Set.Ioi (0 : ℝ), v ^ (2 * k) * polyaKernelPhi v) *
    (∫ w in Set.Ioi (0 : ℝ), w ^ (2 * (n - k)) * charPolyaKernel D χZ .odd1 w)) * (factorial_choose_even_identity hkn).symm

-- ============================================================================
-- SECTION 2: ELEMENTARY EXPONENTIAL `k ≥ 2` TAIL DERIVATIVES & LOG-CURVATURE
-- ============================================================================

private theorem succ_le_two_pow_iq (k : ℕ) : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; push_cast at ih ⊢; linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem k2_pow5_le_32_pow (k : ℕ) : ((k + 2 : ℕ) : ℝ) ^ 5 ≤ 32 * (32 : ℝ) ^ k := by
  have h1 : ((k + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have hk := succ_le_two_pow_iq k
    have h2 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  have h5 := pow_le_pow_left₀ (Nat.cast_nonneg (k + 2)) h1 5
  rw [mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num, ← pow_mul, mul_comm k 5, pow_mul, show (2 : ℝ) ^ 5 = 32 by norm_num] at h5
  exact h5

private theorem exp_neg_le_fact11_div {z : ℝ} (hz : 0 < z) : Real.exp (-z) ≤ 39916800 / z ^ 11 := by
  have h11 : z ^ 11 / (Nat.factorial 11 : ℝ) ≤ Real.exp z :=
    (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg hz.le j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by norm_num : 11 < 12))).trans (Real.sum_le_exp_of_nonneg hz.le 12)
  rw [show (Nat.factorial 11 : ℝ) = 39916800 by norm_num [Nat.factorial]] at h11
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hz 11)]
  have h1 : z ^ 11 ≤ 39916800 * Real.exp z := by linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 39916800)).mp h11]
  calc (Real.exp z)⁻¹ * z ^ 11 ≤ (Real.exp z)⁻¹ * (39916800 * Real.exp z) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos z).le)
    _ = 39916800 := by field_simp [(Real.exp_pos z).ne']

private theorem tsum_k2_pow5_exp_le {z : ℝ} (hz : 20 ≤ z) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) ∧
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) ≤ 64 * Real.exp (-z) := by
  have he_lt : 32 * Real.exp (-z) ≤ 1 / 2 := by
    have h1 := exp_neg_le_fact11_div (by linarith : 0 < z)
    have h2 : 39916800 / z ^ 11 ≤ 39916800 / (20 : ℝ) ^ 11 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hz 11)
    have h3 : 32 * (39916800 / (20 : ℝ) ^ 11) ≤ 1 / 2 := by norm_num
    linarith
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpt : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z) ≤
      (32 * Real.exp (-z)) * (1 / 2 : ℝ) ^ k := fun k => by
    rw [show Real.exp (-(((k + 1 : ℕ) : ℝ)) * z) = Real.exp (-z) * (Real.exp (-z)) ^ k by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring]
    have hpow_le : (32 : ℝ) ^ k * (Real.exp (-z)) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) he_lt k
    calc ((k + 2 : ℕ) : ℝ) ^ 5 * (Real.exp (-z) * (Real.exp (-z)) ^ k)
        ≤ (32 * (32 : ℝ) ^ k) * (Real.exp (-z) * (Real.exp (-z)) ^ k) :=
          mul_le_mul_of_nonneg_right (k2_pow5_le_32_pow k) (by positivity)
      _ = (32 * Real.exp (-z)) * ((32 : ℝ) ^ k * (Real.exp (-z)) ^ k) := by ring
      _ ≤ (32 * Real.exp (-z)) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hsm := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hgeo.mul_left _)
  refine ⟨hsm, (Summable.tsum_le_tsum hpt hsm (hgeo.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private noncomputable def expTailZ (D : ℕ) (w : ℝ) : ℝ :=
  (2 * Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w)

private theorem expTailZ_add (D : ℕ) (w δ : ℝ) : expTailZ D (w + δ) = expTailZ D w * Real.exp (2 * δ) := by
  unfold expTailZ; rw [show 2 * (w + δ) = 2 * w + 2 * δ by ring, Real.exp_add]; ring

private theorem expTailZ_hasDerivAt (D : ℕ) (w : ℝ) : HasDerivAt (expTailZ D) (2 * expTailZ D w) w := by
  unfold expTailZ
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 w := by simpa using (hasDerivAt_id w).const_mul 2
  exact (h1.exp.const_mul (2 * Real.pi / Real.sqrt (D : ℝ))).congr_deriv (by ring)

private noncomputable def expTailF0 (x : ℝ) : ℝ := (x ^ 2 - 2 * x) * Real.exp (-x)
private noncomputable def expTailF1 (x : ℝ) : ℝ := (-2 * x ^ 3 + 8 * x ^ 2 - 4 * x) * Real.exp (-x)
private noncomputable def expTailF2 (x : ℝ) : ℝ := (4 * x ^ 4 - 28 * x ^ 3 + 40 * x ^ 2 - 8 * x) * Real.exp (-x)

private theorem expTailF0_hasDerivAt (x : ℝ) : HasDerivAt expTailF0 ((-x ^ 2 + 4 * x - 2) * Real.exp (-x)) x := by
  unfold expTailF0
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - 2 * s) (2 * x - 2) x :=
    ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by simp)
  exact (h1.mul (hasDerivAt_neg x).exp).congr_deriv (by ring)

private theorem expTailF1_hasDerivAt (x : ℝ) :
    HasDerivAt expTailF1 ((2 * x ^ 3 - 14 * x ^ 2 + 20 * x - 4) * Real.exp (-x)) x := by
  unfold expTailF1
  have h1 : HasDerivAt (fun s : ℝ => -2 * s ^ 3 + 8 * s ^ 2 - 4 * s) (-6 * x ^ 2 + 16 * x - 4) x :=
    ((((hasDerivAt_pow 3 x).const_mul (-2)).add ((hasDerivAt_pow 2 x).const_mul 8)).sub
      ((hasDerivAt_id x).const_mul 4)).congr_deriv (by simp; ring)
  exact (h1.mul (hasDerivAt_neg x).exp).congr_deriv (by ring)

private noncomputable def expTailS0 (D : ℕ) (χZ : ℤ → ℤ) (w : ℝ) : ℝ :=
  ∑' k : ℕ, quadDivisorSum χZ (k + 2) * expTailF0 (((k + 2 : ℕ) : ℝ) * expTailZ D w)

private noncomputable def expTailS1 (D : ℕ) (χZ : ℤ → ℤ) (w : ℝ) : ℝ :=
  ∑' k : ℕ, quadDivisorSum χZ (k + 2) * expTailF1 (((k + 2 : ℕ) : ℝ) * expTailZ D w)

private noncomputable def expTailS2 (D : ℕ) (χZ : ℤ → ℤ) (w : ℝ) : ℝ :=
  ∑' k : ℕ, quadDivisorSum χZ (k + 2) * expTailF2 (((k + 2 : ℕ) : ℝ) * expTailZ D w)

private noncomputable def expTailH (D : ℕ) (w : ℝ) : ℝ :=
  2 * expTailZ D w - 4 - 4 / (expTailZ D w - 2)

private theorem expTailH_hasDerivAt {D : ℕ} {w : ℝ} (hzm2 : expTailZ D w - 2 ≠ 0) :
    HasDerivAt (expTailH D) (4 * expTailZ D w + 8 * expTailZ D w / (expTailZ D w - 2) ^ 2) w := by
  unfold expTailH
  have hz_d := expTailZ_hasDerivAt D w
  have h1 : HasDerivAt (fun t => 2 * expTailZ D t - 4) (4 * expTailZ D w) w :=
    ((hz_d.const_mul 2).sub_const 4).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => 4 / (expTailZ D t - 2)) (-(8 * expTailZ D w / (expTailZ D w - 2) ^ 2)) w :=
    ((hasDerivAt_const w (4 : ℝ)).div (hz_d.sub_const 2) hzm2).congr_deriv (by field_simp [hzm2]; ring)
  exact (h1.sub h2).congr_deriv (by ring)

private theorem expTail_term_bds {D : ℕ} {χZ : ℤ → ℤ} (hqbd : ∀ k : ℕ, |quadDivisorSum χZ k| ≤ (k : ℝ))
    {t : ℝ} (ht : 20 ≤ expTailZ D t) (k : ℕ) :
    |quadDivisorSum χZ (k + 2) * expTailF0 (((k + 2 : ℕ) : ℝ) * expTailZ D t)| ≤
      (2 * expTailZ D t ^ 2 * Real.exp (-expTailZ D t)) *
        (((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * expTailZ D t)) ∧
    |quadDivisorSum χZ (k + 2) * expTailF1 (((k + 2 : ℕ) : ℝ) * expTailZ D t)| ≤
      (14 * expTailZ D t ^ 3 * Real.exp (-expTailZ D t)) *
        (((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * expTailZ D t)) ∧
    |quadDivisorSum χZ (k + 2) * expTailF2 (((k + 2 : ℕ) : ℝ) * expTailZ D t)| ≤
      (80 * expTailZ D t ^ 4 * Real.exp (-expTailZ D t)) *
        (((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * expTailZ D t)) := by
  set z : ℝ := expTailZ D t; set m : ℝ := ((k + 2 : ℕ) : ℝ); set x : ℝ := m * z
  have hz1 : 1 ≤ z := by linarith
  have hm1 : 1 ≤ m := by dsimp only [m]; push_cast; linarith
  have hx1 : 1 ≤ x := by dsimp only [x]; nlinarith
  have hx_le2 : x ≤ x ^ 2 := by nlinarith
  have hx2_le3 : x ^ 2 ≤ x ^ 3 := by nlinarith
  have hx3_le4 : x ^ 3 ≤ x ^ 4 := by nlinarith
  have hm3_le5 : m ^ 3 ≤ m ^ 5 := by
    calc m ^ 3 = m ^ 3 * 1 := (mul_one _).symm
      _ ≤ m ^ 3 * m ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = m ^ 5 := by ring
  have hm4_le5 : m ^ 4 ≤ m ^ 5 := by nlinarith [pow_nonneg (show 0 ≤ m by linarith) 4]
  have hexp_sp : Real.exp (-x) = Real.exp (-z) * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z) := by
    rw [← Real.exp_add]; dsimp only [x, m]; congr 1; push_cast; ring
  have hr : |quadDivisorSum χZ (k + 2)| ≤ m := hqbd (k + 2)
  refine ⟨?_, ?_, ?_⟩
  · unfold expTailF0; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hexp_sp, ← mul_assoc]
    have hp : |x ^ 2 - 2 * x| ≤ 2 * x ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    calc |quadDivisorSum χZ (k + 2)| * |x ^ 2 - 2 * x| * (Real.exp (-z) * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z))
        ≤ m * (2 * (m * z) ^ 2) * (Real.exp (-z) * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hr hp (abs_nonneg _) (by positivity)) (by positivity)
      _ = (2 * z ^ 2 * Real.exp (-z)) * (m ^ 3 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) := by ring
      _ ≤ (2 * z ^ 2 * Real.exp (-z)) * (m ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm3_le5 (Real.exp_pos _).le) (by positivity)
  · unfold expTailF1; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hexp_sp, ← mul_assoc]
    have hp : |-2 * x ^ 3 + 8 * x ^ 2 - 4 * x| ≤ 14 * x ^ 3 := by rw [abs_le]; constructor <;> nlinarith
    calc |quadDivisorSum χZ (k + 2)| * |-2 * x ^ 3 + 8 * x ^ 2 - 4 * x| * (Real.exp (-z) * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z))
        ≤ m * (14 * (m * z) ^ 3) * (Real.exp (-z) * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hr hp (abs_nonneg _) (by positivity)) (by positivity)
      _ = (14 * z ^ 3 * Real.exp (-z)) * (m ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) := by ring
      _ ≤ (14 * z ^ 3 * Real.exp (-z)) * (m ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm4_le5 (Real.exp_pos _).le) (by positivity)
  · unfold expTailF2; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hexp_sp, ← mul_assoc]
    have hp : |4 * x ^ 4 - 28 * x ^ 3 + 40 * x ^ 2 - 8 * x| ≤ 80 * x ^ 4 := by rw [abs_le]; constructor <;> nlinarith
    calc |quadDivisorSum χZ (k + 2)| * |4 * x ^ 4 - 28 * x ^ 3 + 40 * x ^ 2 - 8 * x| *
          (Real.exp (-z) * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z))
        ≤ m * (80 * (m * z) ^ 4) * (Real.exp (-z) * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hr hp (abs_nonneg _) (by positivity)) (by positivity)
      _ = (80 * z ^ 4 * Real.exp (-z)) * (m ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) := by ring

private theorem dedekindQuadExpKernel_two_split {D : ℕ} {χZ : ℤ → ℤ}
    (hq1 : quadDivisorSum χZ 1 = 1) (hqbd : ∀ k : ℕ, |quadDivisorSum χZ k| ≤ (k : ℝ))
    {t : ℝ} (ht : 20 ≤ expTailZ D t) :
    dedekindQuadExpKernel D χZ (2 * t) =
      (2 * Real.sqrt (D : ℝ) * Real.exp t * expTailF0 (expTailZ D t)) *
        (1 + expTailS0 D χZ t / expTailF0 (expTailZ D t)) ∧
    |expTailS0 D χZ t| ≤ 128 * expTailZ D t ^ 2 * Real.exp (-expTailZ D t) * Real.exp (-expTailZ D t) := by
  have hF0_pos : 0 < expTailF0 (expTailZ D t) := by unfold expTailF0; exact mul_pos (by nlinarith) (Real.exp_pos _)
  have hsum_t := tsum_k2_pow5_exp_le ht
  have hsm_tail : Summable (fun k : ℕ => ‖quadDivisorSum χZ (k + 2) * expTailF0 (((k + 2 : ℕ) : ℝ) * expTailZ D t)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (expTail_term_bds hqbd ht k).1) (hsum_t.1.mul_left _)
  have hbd : |expTailS0 D χZ t| ≤ 128 * expTailZ D t ^ 2 * Real.exp (-expTailZ D t) * Real.exp (-expTailZ D t) := by
    unfold expTailS0
    have h1 := norm_tsum_le_tsum_norm hsm_tail; rw [Real.norm_eq_abs] at h1
    refine h1.trans ((Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact (expTail_term_bds hqbd ht k).1)
      hsm_tail (hsum_t.1.mul_left _)).trans ?_)
    rw [tsum_mul_left]
    calc 2 * expTailZ D t ^ 2 * Real.exp (-expTailZ D t) *
          ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * expTailZ D t)
        ≤ 2 * expTailZ D t ^ 2 * Real.exp (-expTailZ D t) * (64 * Real.exp (-expTailZ D t)) :=
          mul_le_mul_of_nonneg_left hsum_t.2 (by positivity)
      _ = _ := by ring
  have hsum_k : Summable (fun k : ℕ => quadDivisorSum χZ (k + 1) *
      ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t)) ^ 2 -
        2 * (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t))) *
      Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t)))) := by
    rw [← summable_nat_add_iff 1]
    refine (Summable.of_norm hsm_tail).congr fun k => ?_
    unfold expTailF0 expTailZ; rw [show k + 1 + 1 = k + 2 by ring,
      show ((k + 2 : ℕ) : ℝ) * (2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp (2 * t)) =
        2 * Real.pi * ((k + 2 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t) by ring]; ring
  refine ⟨?_, hbd⟩
  unfold dedekindQuadExpKernel; rw [hsum_k.tsum_eq_zero_add, show 2 * t / 2 = t by ring]
  have h0_t : quadDivisorSum χZ (0 + 1) *
      ((2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t)) ^ 2 -
        2 * (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t))) *
      Real.exp (-(2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t))) = expTailF0 (expTailZ D t) := by
    unfold expTailF0 expTailZ; simp only [zero_add, Nat.cast_one, mul_one, hq1, one_mul]
  have htl : (∑' k : ℕ, quadDivisorSum χZ (k + 1 + 1) *
      ((2 * Real.pi * ((k + 1 + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t)) ^ 2 -
        2 * (2 * Real.pi * ((k + 1 + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t))) *
      Real.exp (-(2 * Real.pi * ((k + 1 + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t)))) = expTailS0 D χZ t := by
    unfold expTailS0 expTailF0 expTailZ; refine tsum_congr fun k => ?_
    rw [show k + 1 + 1 = k + 2 by ring,
      show ((k + 2 : ℕ) : ℝ) * (2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp (2 * t)) =
        2 * Real.pi * ((k + 2 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp (2 * t) by ring]; ring
  rw [h0_t, htl]; field_simp [hF0_pos.ne']

private theorem expTail_norm_tsum_le {D : ℕ} {g : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {w : ℝ} (hzw : 20 ≤ expTailZ D w)
    (hg : ∀ k : ℕ, |g k| ≤ C * (((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * expTailZ D w))) :
    |∑' k : ℕ, g k| ≤ 64 * C * Real.exp (-expTailZ D w) := by
  have hsum_w := tsum_k2_pow5_exp_le hzw
  have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by rw [Real.norm_eq_abs]; exact hg k) (hsum_w.1.mul_left _)
  have h1 := norm_tsum_le_tsum_norm hsm; rw [Real.norm_eq_abs] at h1
  refine h1.trans ((Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hg k) hsm (hsum_w.1.mul_left _)).trans ?_)
  rw [tsum_mul_left]; calc C * _ ≤ C * (64 * Real.exp (-expTailZ D w)) := mul_le_mul_of_nonneg_left hsum_w.2 hC
    _ = _ := by ring

private theorem expTail_derivs_and_bounds {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (hq1 : quadDivisorSum χZ 1 = 1) (hqbd : ∀ k : ℕ, |quadDivisorSum χZ k| ≤ (k : ℝ))
    {w : ℝ} (hzw : 24 ≤ expTailZ D w) :
    HasDerivAt (expTailS0 D χZ) (expTailS1 D χZ w) w ∧
    HasDerivAt (expTailS1 D χZ) (expTailS2 D χZ w) w ∧
    |expTailS0 D χZ w| ≤ 128 * expTailZ D w ^ 2 * Real.exp (-expTailZ D w) * Real.exp (-expTailZ D w) ∧
    |expTailS1 D χZ w| ≤ 896 * expTailZ D w ^ 3 * Real.exp (-expTailZ D w) * Real.exp (-expTailZ D w) ∧
    |expTailS2 D χZ w| ≤ 5120 * expTailZ D w ^ 4 * Real.exp (-expTailZ D w) * Real.exp (-expTailZ D w) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hz_pos : ∀ t : ℝ, 0 < expTailZ D t := fun t => by unfold expTailZ; positivity
  have he_lo : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have he_hi : Real.exp (1 / 10 : ℝ) ≤ 2 := by
    have h1 : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10 : ℝ))⁻¹ := by rw [← Real.exp_neg]; exact he_lo
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 10) h1; rw [inv_inv] at h2; linarith
  have hz_lo_eq : expTailZ D (w - 1 / 20) = expTailZ D w * Real.exp (-(1 / 10 : ℝ)) := by
    rw [show w - 1 / 20 = w + (-(1 / 20 : ℝ)) by ring, expTailZ_add]; congr 2; ring
  have hz_hi_eq : expTailZ D (w + 1 / 20) = expTailZ D w * Real.exp (1 / 10 : ℝ) := by
    rw [expTailZ_add]; congr 2; ring
  set z_lo : ℝ := expTailZ D (w - 1 / 20)
  have hz_lo_20 : 20 ≤ z_lo := by dsimp only [z_lo]; nlinarith [hz_lo_eq, he_lo]
  have hball_z : ∀ t ∈ Metric.ball w (1 / 20 : ℝ), 20 ≤ expTailZ D t ∧ expTailZ D t ≤ 2 * expTailZ D w ∧
      z_lo ≤ expTailZ D t := fun t ht => by
    have hlt := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    have hge : z_lo ≤ expTailZ D t := by dsimp only [z_lo, expTailZ]; gcongr; linarith
    have hle : expTailZ D t ≤ expTailZ D (w + 1 / 20) := by unfold expTailZ; gcongr; linarith
    exact ⟨by linarith, by nlinarith [hz_hi_eq, he_hi], hge⟩
  have hsum_base := (tsum_k2_pow5_exp_le hz_lo_20).1
  have hsum_w := tsum_k2_pow5_exp_le (by linarith : 20 ≤ expTailZ D w)
  have hsm0_w : Summable (fun k : ℕ => quadDivisorSum χZ (k + 2) * expTailF0 (((k + 2 : ℕ) : ℝ) * expTailZ D w)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (expTail_term_bds hqbd (by linarith) k).1) (hsum_w.1.mul_left _))
  have hsm1_w : Summable (fun k : ℕ => quadDivisorSum χZ (k + 2) * expTailF1 (((k + 2 : ℕ) : ℝ) * expTailZ D w)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (expTail_term_bds hqbd (by linarith) k).2.1) (hsum_w.1.mul_left _))
  have hd0 : HasDerivAt (expTailS0 D χZ) (expTailS1 D χZ w) w := by
    unfold expTailS0 expTailS1
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k t => quadDivisorSum χZ (k + 2) * expTailF0 (((k + 2 : ℕ) : ℝ) * expTailZ D t))
      (g' := fun k t => quadDivisorSum χZ (k + 2) * expTailF1 (((k + 2 : ℕ) : ℝ) * expTailZ D t))
      (u := fun k => (112 * expTailZ D w ^ 3 * Real.exp (-z_lo)) *
        (((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z_lo)))
      (hsum_base.mul_left _) Metric.isOpen_ball (convex_ball w (1 / 20 : ℝ)).isPreconnected
      (fun k t _ => by
        have hx_d : HasDerivAt (fun s => ((k + 2 : ℕ) : ℝ) * expTailZ D s) (2 * (((k + 2 : ℕ) : ℝ) * expTailZ D t)) t :=
          ((expTailZ_hasDerivAt D t).const_mul ((k + 2 : ℕ) : ℝ)).congr_deriv (by ring)
        exact (((expTailF0_hasDerivAt _).comp t hx_d).const_mul (quadDivisorSum χZ (k + 2))).congr_deriv
          (by unfold expTailF1; ring))
      (fun k t ht => by
        rw [Real.norm_eq_abs]; have ⟨h20, h2w, hge⟩ := hball_z t ht
        refine (expTail_term_bds hqbd h20 k).2.1.trans (mul_le_mul ?_
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)])) (by positivity))
          (by positivity) (by positivity))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz_pos t).le h2w 3) (by norm_num))
          (show Real.exp (-expTailZ D t) ≤ Real.exp (-z_lo) from Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20)) hsm0_w (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20))
  have hd1 : HasDerivAt (expTailS1 D χZ) (expTailS2 D χZ w) w := by
    unfold expTailS1 expTailS2
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k t => quadDivisorSum χZ (k + 2) * expTailF1 (((k + 2 : ℕ) : ℝ) * expTailZ D t))
      (g' := fun k t => quadDivisorSum χZ (k + 2) * expTailF2 (((k + 2 : ℕ) : ℝ) * expTailZ D t))
      (u := fun k => (1280 * expTailZ D w ^ 4 * Real.exp (-z_lo)) *
        (((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z_lo)))
      (hsum_base.mul_left _) Metric.isOpen_ball (convex_ball w (1 / 20 : ℝ)).isPreconnected
      (fun k t _ => by
        have hx_d : HasDerivAt (fun s => ((k + 2 : ℕ) : ℝ) * expTailZ D s) (2 * (((k + 2 : ℕ) : ℝ) * expTailZ D t)) t :=
          ((expTailZ_hasDerivAt D t).const_mul ((k + 2 : ℕ) : ℝ)).congr_deriv (by ring)
        exact (((expTailF1_hasDerivAt _).comp t hx_d).const_mul (quadDivisorSum χZ (k + 2))).congr_deriv
          (by unfold expTailF2; ring))
      (fun k t ht => by
        rw [Real.norm_eq_abs]; have ⟨h20, h2w, hge⟩ := hball_z t ht
        refine (expTail_term_bds hqbd h20 k).2.2.trans (mul_le_mul ?_
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)])) (by positivity))
          (by positivity) (by positivity))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz_pos t).le h2w 4) (by norm_num))
          (show Real.exp (-expTailZ D t) ≤ Real.exp (-z_lo) from Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20)) hsm1_w (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20))
  exact ⟨hd0, hd1, (dedekindQuadExpKernel_two_split hq1 hqbd (by linarith : 20 ≤ expTailZ D w)).2,
    (expTail_norm_tsum_le (D := D) (by positivity) (by linarith) fun k => (expTail_term_bds hqbd (by linarith) k).2.1).trans_eq (by ring),
    (expTail_norm_tsum_le (D := D) (by positivity) (by linarith) fun k => (expTail_term_bds hqbd (by linarith) k).2.2).trans_eq (by ring)⟩

private noncomputable def expTailR0 (D : ℕ) (χZ : ℤ → ℤ) (w : ℝ) : ℝ :=
  expTailS0 D χZ w / expTailF0 (expTailZ D w)

private noncomputable def expTailR1 (D : ℕ) (χZ : ℤ → ℤ) (w : ℝ) : ℝ :=
  expTailS1 D χZ w / expTailF0 (expTailZ D w) + expTailH D w * expTailR0 D χZ w

private noncomputable def expTailR2 (D : ℕ) (χZ : ℤ → ℤ) (w : ℝ) : ℝ :=
  expTailS2 D χZ w / expTailF0 (expTailZ D w) +
    2 * expTailH D w * (expTailS1 D χZ w / expTailF0 (expTailZ D w)) +
    (4 * expTailZ D w + 8 * expTailZ D w / (expTailZ D w - 2) ^ 2 + expTailH D w ^ 2) *
      expTailR0 D χZ w

private theorem expTail_ratio_derivs_and_bounds {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (hq1 : quadDivisorSum χZ 1 = 1) (hqbd : ∀ k : ℕ, |quadDivisorSum χZ k| ≤ (k : ℝ))
    {w : ℝ} (hzw : 24 ≤ expTailZ D w) :
    HasDerivAt (expTailR0 D χZ) (expTailR1 D χZ w) w ∧
    HasDerivAt (expTailR1 D χZ) (expTailR2 D χZ w) w ∧
    |expTailR0 D χZ w| ≤ 1 / 1000 ∧ |expTailR1 D χZ w| ≤ 1 / 100 ∧ |expTailR2 D χZ w| ≤ 1 / 2 := by
  set z : ℝ := expTailZ D w
  have hz_pos : 0 < z := by linarith
  have hzm2 : 0 < z - 2 := by linarith
  have hF0_pos : 0 < expTailF0 z := by unfold expTailF0; exact mul_pos (by nlinarith) (Real.exp_pos _)
  have hF0_ge : (1 / 2 : ℝ) * z ^ 2 * Real.exp (-z) ≤ expTailF0 z := by
    unfold expTailF0; exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have htail := expTail_derivs_and_bounds hD2 hq1 hqbd hzw
  have hF0z_d : HasDerivAt (fun t => expTailF0 (expTailZ D t)) (-expTailH D w * expTailF0 z) w := by
    refine ((expTailF0_hasDerivAt z).comp w (expTailZ_hasDerivAt D w)).congr_deriv ?_
    unfold expTailH expTailF0; dsimp only [z] at hzm2 ⊢; field_simp [hzm2.ne']; ring
  have hhh_d : HasDerivAt (expTailH D) (4 * z + 8 * z / (z - 2) ^ 2) w := expTailH_hasDerivAt hzm2.ne'
  have hR0_d : HasDerivAt (expTailR0 D χZ) (expTailR1 D χZ w) w := by
    unfold expTailR0 expTailR1; refine (htail.1.div hF0z_d hF0_pos.ne').congr_deriv ?_
    unfold expTailR0; dsimp only [z]; field_simp [hF0_pos.ne']; ring
  have hS1_d : HasDerivAt (fun t => expTailS1 D χZ t / expTailF0 (expTailZ D t))
      (expTailS2 D χZ w / expTailF0 z + expTailH D w * (expTailS1 D χZ w / expTailF0 z)) w := by
    refine (htail.2.1.div hF0z_d hF0_pos.ne').congr_deriv ?_; dsimp only [z]; field_simp [hF0_pos.ne']; ring
  have hR1_d : HasDerivAt (expTailR1 D χZ) (expTailR2 D χZ w) w := by
    unfold expTailR1 expTailR2; refine (hS1_d.add (hhh_d.mul hR0_d)).congr_deriv ?_; unfold expTailR1; dsimp only [z]; ring
  have hR0_le : |expTailR0 D χZ w| ≤ 256 * Real.exp (-z) := by
    unfold expTailR0; rw [abs_div, abs_of_pos hF0_pos, div_le_iff₀ hF0_pos]
    exact (htail.2.2.1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hF0_ge (by positivity : 0 ≤ 256 * Real.exp (-z)))
  have hS1_le : |expTailS1 D χZ w / expTailF0 z| ≤ 1792 * z * Real.exp (-z) := by
    rw [abs_div, abs_of_pos hF0_pos, div_le_iff₀ hF0_pos]
    exact (htail.2.2.2.1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hF0_ge (by positivity : 0 ≤ 1792 * z * Real.exp (-z)))
  have hS2_le : |expTailS2 D χZ w / expTailF0 z| ≤ 10240 * z ^ 2 * Real.exp (-z) := by
    rw [abs_div, abs_of_pos hF0_pos, div_le_iff₀ hF0_pos]
    exact (htail.2.2.2.2.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hF0_ge (by positivity : 0 ≤ 10240 * z ^ 2 * Real.exp (-z)))
  have h4div : 0 < 4 / (z - 2) ∧ 4 / (z - 2) ≤ 1 := ⟨by positivity, (div_le_one hzm2).mpr (by linarith)⟩
  have hhh_pos : 0 ≤ expTailH D w := by unfold expTailH; dsimp only [z] at h4div hzw ⊢; linarith
  have hhh_le : expTailH D w ≤ 2 * z := by unfold expTailH; dsimp only [z] at h4div hzw ⊢; linarith
  have h8div : 0 ≤ 8 * z / (z - 2) ^ 2 ∧ 8 * z / (z - 2) ^ 2 ≤ z :=
    ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos hzm2)).mpr (by nlinarith)⟩
  have hexp11 := exp_neg_le_fact11_div hz_pos
  have he0_bd : Real.exp (-z) ≤ 39916800 / (24 : ℝ) ^ 11 :=
    hexp11.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hzw 11))
  have he1_bd : z * Real.exp (-z) ≤ 39916800 / (24 : ℝ) ^ 10 := by
    calc z * Real.exp (-z) ≤ z * (39916800 / z ^ 11) := mul_le_mul_of_nonneg_left hexp11 hz_pos.le
      _ = 39916800 / z ^ 10 := by field_simp [hz_pos.ne']
      _ ≤ 39916800 / (24 : ℝ) ^ 10 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hzw 10)
  have he2_bd : z ^ 2 * Real.exp (-z) ≤ 39916800 / (24 : ℝ) ^ 9 := by
    calc z ^ 2 * Real.exp (-z) ≤ z ^ 2 * (39916800 / z ^ 11) := mul_le_mul_of_nonneg_left hexp11 (sq_nonneg z)
      _ = 39916800 / z ^ 9 := by field_simp [hz_pos.ne']
      _ ≤ 39916800 / (24 : ℝ) ^ 9 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hzw 9)
  have hbR0 : |expTailR0 D χZ w| ≤ 1 / 1000 := by
    have hnum : 256 * (39916800 / (24 : ℝ) ^ 11) ≤ 1 / 1000 := by norm_num
    linarith
  have hbR1 : |expTailR1 D χZ w| ≤ 1 / 100 := by
    have htri : |expTailR1 D χZ w| ≤ |expTailS1 D χZ w / expTailF0 z| + expTailH D w * |expTailR0 D χZ w| := by
      unfold expTailR1; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hhh_pos])
    have h2 : expTailH D w * |expTailR0 D χZ w| ≤ 512 * z * Real.exp (-z) :=
      (mul_le_mul hhh_le hR0_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnum : 2304 * (39916800 / (24 : ℝ) ^ 10) ≤ 1 / 100 := by norm_num
    linarith
  have hbR2 : |expTailR2 D χZ w| ≤ 1 / 2 := by
    have htri : |expTailR2 D χZ w| ≤ |expTailS2 D χZ w / expTailF0 z| +
        2 * expTailH D w * |expTailS1 D χZ w / expTailF0 z| +
        (4 * z + 8 * z / (z - 2) ^ 2 + expTailH D w ^ 2) * |expTailR0 D χZ w| := by
      unfold expTailR2
      have h1 := abs_add_le (expTailS2 D χZ w / expTailF0 z) (2 * expTailH D w * (expTailS1 D χZ w / expTailF0 z))
      have h2 := abs_add_le (expTailS2 D χZ w / expTailF0 z + 2 * expTailH D w * (expTailS1 D χZ w / expTailF0 z))
        ((4 * z + 8 * z / (z - 2) ^ 2 + expTailH D w ^ 2) * expTailR0 D χZ w)
      have h3 : |2 * expTailH D w * (expTailS1 D χZ w / expTailF0 z)| =
          2 * expTailH D w * |expTailS1 D χZ w / expTailF0 z| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * expTailH D w)]
      have h4 : |(4 * z + 8 * z / (z - 2) ^ 2 + expTailH D w ^ 2) * expTailR0 D χZ w| =
          (4 * z + 8 * z / (z - 2) ^ 2 + expTailH D w ^ 2) * |expTailR0 D χZ w| := by
        rw [abs_mul, abs_of_nonneg (by nlinarith [h8div.1, sq_nonneg (expTailH D w)])]
      dsimp only [z] at h1 h2 h3 h4 ⊢; linarith
    have hterm2 : 2 * expTailH D w * |expTailS1 D χZ w / expTailF0 z| ≤ 7168 * z ^ 2 * Real.exp (-z) :=
      (mul_le_mul (by linarith : 2 * expTailH D w ≤ 4 * z) hS1_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hterm3 : (4 * z + 8 * z / (z - 2) ^ 2 + expTailH D w ^ 2) * |expTailR0 D χZ w| ≤ 1280 * z ^ 2 * Real.exp (-z) :=
      (mul_le_mul (by nlinarith [hhh_le, h8div.2, hzw] : 4 * z + 8 * z / (z - 2) ^ 2 + expTailH D w ^ 2 ≤ 5 * z ^ 2)
        hR0_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnum : 18688 * (39916800 / (24 : ℝ) ^ 9) ≤ 1 / 2 := by norm_num
    linarith
  exact ⟨hR0_d, hR1_d, hbR0, hbR1, hbR2⟩

private theorem dedekindQuadExpKernel_tail_log_bounds {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (hq1 : quadDivisorSum χZ 1 = 1) (hqbd : ∀ k : ℕ, |quadDivisorSum χZ k| ≤ (k : ℝ)) :
    let Φ : ℝ → ℝ := fun w => dedekindQuadExpKernel D χZ (2 * w)
    let w₁ : ℝ := max 1 ((1 / 2 : ℝ) * Real.log (12 * Real.sqrt (D : ℝ) / Real.pi)) + 1
    let c : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ)
    1 ≤ w₁ ∧ 0 < c ∧
    (∀ w : ℝ, w₁ ≤ w → 0 < Φ w) ∧
    (∀ w : ℝ, w₁ ≤ w → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) w) w) ∧
    (∀ w : ℝ, w₁ ≤ w → HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) w) w) ∧
    (∀ w : ℝ, w₁ ≤ w → deriv (fun t => Real.log (Φ t)) w ≤ 0) ∧
    (∀ w : ℝ, w₁ ≤ w → (39 / 10 : ℝ) * c * Real.exp (2 * w) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) w) ∧
    (∀ w : ℝ, w₁ ≤ w → -deriv (fun t => Real.log (Φ t)) w ≤ (41 / 20 : ℝ) * c * Real.exp (2 * w)) ∧
    (∀ w : ℝ, w₁ ≤ w → -iteratedDeriv 2 (fun t => Real.log (Φ t)) w ≤ (42 / 10 : ℝ) * c * Real.exp (2 * w)) ∧
    ((1 / 3 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) w₁) ≤ -deriv (fun t => Real.log (Φ t)) w₁) ∧
    (-deriv (fun t => Real.log (Φ t)) w₁ ≤ (3 / 5 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) w₁)) := by
  intro Φ w₁ c
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  set w₀ : ℝ := max 1 ((1 / 2 : ℝ) * Real.log (12 * Real.sqrt (D : ℝ) / Real.pi))
  have hw₀1 : 1 ≤ w₀ := le_max_left _ _
  have hw₁_eq : w₁ = w₀ + 1 := rfl
  have hw₁1 : 1 ≤ w₁ := by linarith
  have hzw_ge : ∀ w : ℝ, w₀ ≤ w → 24 ≤ expTailZ D w := fun w hw => by
    have hge : (1 / 2 : ℝ) * Real.log (12 * Real.sqrt (D : ℝ) / Real.pi) ≤ w := le_trans (le_max_right _ _) hw
    have hexp : 12 * Real.sqrt (D : ℝ) / Real.pi ≤ Real.exp (2 * w) := by
      have h1 := Real.exp_le_exp.mpr (show Real.log (12 * Real.sqrt (D : ℝ) / Real.pi) ≤ 2 * w by linarith)
      rwa [Real.exp_log (by positivity)] at h1
    dsimp only [expTailZ]
    have hmul : (2 * Real.pi / Real.sqrt (D : ℝ)) * (12 * Real.sqrt (D : ℝ) / Real.pi) = 24 := by
      field_simp [hsrD.ne', Real.pi_ne_zero]; ring
    nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 * Real.pi / Real.sqrt (D : ℝ))]
  let M : ℝ → ℝ := fun w => 2 * Real.sqrt (D : ℝ) * Real.exp w * expTailF0 (expTailZ D w)
  have hM_pos : ∀ w : ℝ, 20 ≤ expTailZ D w → 0 < M w := fun w hw => by
    dsimp only [M]; unfold expTailF0; exact mul_pos (by positivity) (mul_pos (by nlinarith) (Real.exp_pos _))
  let L1 : ℝ → ℝ := fun w => (1 - expTailH D w) + expTailR1 D χZ w / (1 + expTailR0 D χZ w)
  let L2 : ℝ → ℝ := fun w => -(4 * expTailZ D w + 8 * expTailZ D w / (expTailZ D w - 2) ^ 2) +
    (expTailR2 D χZ w * (1 + expTailR0 D χZ w) - expTailR1 D χZ w ^ 2) / (1 + expTailR0 D χZ w) ^ 2
  have hpos_tail : ∀ w : ℝ, w₀ ≤ w → 0 < Φ w := fun w hw => by
    dsimp only [Φ]; rw [(dedekindQuadExpKernel_two_split hq1 hqbd (by linarith [hzw_ge w hw])).1]
    have h1 := (abs_le.mp (expTail_ratio_derivs_and_bounds hD2 hq1 hqbd (hzw_ge w hw)).2.2.1).1
    exact mul_pos (hM_pos w (by linarith [hzw_ge w hw])) (by unfold expTailR0 at h1; linarith)
  have hlog_d1 : ∀ w : ℝ, w₀ ≤ w → HasDerivAt (fun t => Real.log (Φ t)) (L1 w) w := fun w hw => by
    have hzw := hzw_ge w hw
    have hR := expTail_ratio_derivs_and_bounds hD2 hq1 hqbd hzw
    have h1R_pos : 0 < 1 + expTailR0 D χZ w := by linarith [(abs_le.mp hR.2.2.1).1]
    have hM_d : HasDerivAt M ((1 - expTailH D w) * M w) w := by
      have hpre_d : HasDerivAt (fun t => 2 * Real.sqrt (D : ℝ) * Real.exp t) (2 * Real.sqrt (D : ℝ) * Real.exp w) w :=
        (Real.hasDerivAt_exp w).const_mul _
      refine (hpre_d.mul ((expTailF0_hasDerivAt _).comp w (expTailZ_hasDerivAt D w))).congr_deriv ?_
      dsimp only [M]; unfold expTailH expTailF0; simp only [Function.comp_apply]
      have hzm2 : expTailZ D w - 2 ≠ 0 := by linarith
      field_simp [hzm2]; ring
    have hlogM : HasDerivAt (fun t => Real.log (M t)) (1 - expTailH D w) w := by
      have hMp := hM_pos w (by linarith)
      exact (hM_d.log hMp.ne').congr_deriv (by field_simp [hMp.ne'])
    have hlogR : HasDerivAt (fun t => Real.log (1 + expTailR0 D χZ t))
        (expTailR1 D χZ w / (1 + expTailR0 D χZ w)) w := (hR.1.const_add 1).log h1R_pos.ne'
    have hev : (fun t => Real.log (Φ t)) =ᶠ[𝓝 w] fun t => Real.log (M t) + Real.log (1 + expTailR0 D χZ t) := by
      filter_upwards [Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 20)] with t ht
      have hlt := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
      have he_lo : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      have hz_lo_eq : expTailZ D (w - 1 / 20) = expTailZ D w * Real.exp (-(1 / 10 : ℝ)) := by
        rw [show w - 1 / 20 = w + (-(1 / 20 : ℝ)) by ring, expTailZ_add]; congr 2; ring
      have hz_20 : 20 ≤ expTailZ D t := by
        have h1 : expTailZ D (w - 1 / 20) ≤ expTailZ D t := by unfold expTailZ; gcongr; linarith
        nlinarith [hz_lo_eq, he_lo]
      have hsp := dedekindQuadExpKernel_two_split hq1 hqbd hz_20
      have hF0_t : 0 < expTailF0 (expTailZ D t) := by unfold expTailF0; exact mul_pos (by nlinarith) (Real.exp_pos _)
      have hR0_t : |expTailR0 D χZ t| ≤ 256 * Real.exp (-expTailZ D t) := by
        unfold expTailR0; rw [abs_div, abs_of_pos hF0_t, div_le_iff₀ hF0_t]
        exact (hsp.2.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * expTailZ D t ^ 2 * Real.exp (-expTailZ D t) ≤
          expTailF0 (expTailZ D t) by unfold expTailF0; exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le)
          (by positivity : 0 ≤ 256 * Real.exp (-expTailZ D t)))
      have he20 : Real.exp (-expTailZ D t) ≤ 39916800 / (20 : ℝ) ^ 11 :=
        (exp_neg_le_fact11_div (by linarith)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hz_20 11))
      have h1Rt : 0 < 1 + expTailR0 D χZ t := by
        have : 256 * (39916800 / (20 : ℝ) ^ 11) ≤ 1 / 2 := by norm_num
        linarith [(abs_le.mp hR0_t).1]
      dsimp only [Φ, M]; rw [hsp.1]; exact Real.log_mul (hM_pos t hz_20).ne' h1Rt.ne'
    exact (hlogM.add hlogR).congr_of_eventuallyEq hev
  have hderiv_eq_L1 : ∀ w : ℝ, w₀ ≤ w → deriv (fun t => Real.log (Φ t)) w = L1 w :=
    fun w hw => (hlog_d1 w hw).deriv
  have hlog_d2 : ∀ w : ℝ, w₁ ≤ w → HasDerivAt (deriv (fun t => Real.log (Φ t))) (L2 w) w := fun w hw => by
    have hw_gt : w₀ < w := by linarith only [hw, hw₁_eq]
    have hzw := hzw_ge w hw_gt.le
    have hR := expTail_ratio_derivs_and_bounds hD2 hq1 hqbd hzw
    have h1R_ne : 1 + expTailR0 D χZ w ≠ 0 := by linarith [(abs_le.mp hR.2.2.1).1]
    have hM_d2 : HasDerivAt (fun t => 1 - expTailH D t)
        (-(4 * expTailZ D w + 8 * expTailZ D w / (expTailZ D w - 2) ^ 2)) w :=
      ((hasDerivAt_const w (1 : ℝ)).sub (expTailH_hasDerivAt (by linarith))).congr_deriv (by ring)
    have hq_d : HasDerivAt (fun t => expTailR1 D χZ t / (1 + expTailR0 D χZ t))
        ((expTailR2 D χZ w * (1 + expTailR0 D χZ w) - expTailR1 D χZ w ^ 2) / (1 + expTailR0 D χZ w) ^ 2) w :=
      (hR.2.1.div (hR.1.const_add 1) h1R_ne).congr_deriv (by ring)
    exact (hM_d2.add hq_d).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hw_gt) fun t ht => hderiv_eq_L1 t ht.le)
  have hbounds_w : ∀ w : ℝ, w₁ ≤ w →
      (33 / 20 : ℝ) * expTailZ D w ≤ -deriv (fun t => Real.log (Φ t)) w ∧
      -deriv (fun t => Real.log (Φ t)) w ≤ (41 / 20 : ℝ) * expTailZ D w ∧
      (39 / 10 : ℝ) * expTailZ D w ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) w ∧
      -iteratedDeriv 2 (fun t => Real.log (Φ t)) w ≤ (42 / 10 : ℝ) * expTailZ D w := fun w hw => by
    have hw0 : w₀ ≤ w := by linarith only [hw, hw₁_eq]
    have hzw := hzw_ge w hw0
    have hzm2 : 0 < expTailZ D w - 2 := by linarith
    have hR := expTail_ratio_derivs_and_bounds hD2 hq1 hqbd hzw
    have h1R_lo : (999 / 1000 : ℝ) ≤ 1 + expTailR0 D χZ w := by linarith [(abs_le.mp hR.2.2.1).1]
    have h1R_hi : 1 + expTailR0 D χZ w ≤ 1001 / 1000 := by linarith [(abs_le.mp hR.2.2.1).2]
    have hR1_div : |expTailR1 D χZ w / (1 + expTailR0 D χZ w)| ≤ 1 / 50 := by
      rw [abs_div, abs_of_pos (show 0 < 1 + expTailR0 D χZ w by linarith), div_le_iff₀ (by linarith)]
      linarith [hR.2.2.2.1]
    have hR2_div : |(expTailR2 D χZ w * (1 + expTailR0 D χZ w) - expTailR1 D χZ w ^ 2) /
        (1 + expTailR0 D χZ w) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (show 0 < (1 + expTailR0 D χZ w) ^ 2 by positivity), div_le_iff₀ (by positivity)]
      have hnum : |expTailR2 D χZ w * (1 + expTailR0 D χZ w) - expTailR1 D χZ w ^ 2| ≤
          |expTailR2 D χZ w| * (1 + expTailR0 D χZ w) + |expTailR1 D χZ w| ^ 2 :=
        (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (show 0 < 1 + expTailR0 D χZ w by linarith), abs_pow])
      have hR1_sq : |expTailR1 D χZ w| ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith [hR.2.2.2.1, abs_nonneg (expTailR1 D χZ w)]
      nlinarith [hR.2.2.2.2, h1R_lo, h1R_hi]
    have h4div : 0 < 4 / (expTailZ D w - 2) ∧ 4 / (expTailZ D w - 2) ≤ 1 :=
      ⟨by positivity, (div_le_one hzm2).mpr (by linarith)⟩
    have h8div : 0 ≤ 8 * expTailZ D w / (expTailZ D w - 2) ^ 2 ∧
        8 * expTailZ D w / (expTailZ D w - 2) ^ 2 ≤ (1 / 10 : ℝ) * expTailZ D w :=
      ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos hzm2)).mpr (by nlinarith)⟩
    have hL2_val : iteratedDeriv 2 (fun t => Real.log (Φ t)) w = L2 w := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact (hlog_d2 w hw).deriv
    rw [hderiv_eq_L1 w hw0, hL2_val]; dsimp only [L1, L2]; unfold expTailH
    have h1a := abs_le.mp hR1_div; have h2a := abs_le.mp hR2_div
    refine ⟨by linarith only [h4div.2, h1a.2, hzw], by linarith only [h4div.1, h1a.1, hzw],
      by linarith only [h8div.1, h2a.2, hzw], by linarith only [h8div.2, h2a.1, hzw]⟩
  have hzeq : ∀ w : ℝ, c * Real.exp (2 * w) = expTailZ D w := fun _ => rfl
  refine ⟨hw₁1, hc_pos, fun w hw => hpos_tail w (by linarith only [hw, hw₁_eq]),
    fun w hw => by rw [hderiv_eq_L1 w (by linarith only [hw, hw₁_eq])]; exact hlog_d1 w (by linarith only [hw, hw₁_eq]),
    fun w hw => by
      have h2 := hlog_d2 w hw
      rwa [show iteratedDeriv 2 (fun t => Real.log (Φ t)) w = L2 w by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact h2.deriv],
    fun w hw => by have hb := (hbounds_w w hw).1; have hz := hzw_ge w (by linarith only [hw, hw₁_eq]); linarith only [hb, hz],
    fun w hw => by have hb := (hbounds_w w hw).2.2.1; rw [mul_assoc, hzeq w]; exact hb,
    fun w hw => by have hb := (hbounds_w w hw).2.1; rw [mul_assoc, hzeq w]; exact hb,
    fun w hw => by have hb := (hbounds_w w hw).2.2.2; rw [mul_assoc, hzeq w]; exact hb,
    by have hb := hbounds_w w₁ le_rfl; have hz := hzw_ge w₁ (by linarith only [hw₁_eq]); linarith only [hb.1, hb.2.2.2, hz],
    by have hb := hbounds_w w₁ le_rfl; have hz := hzw_ge w₁ (by linarith only [hw₁_eq]); linarith only [hb.2.1, hb.2.2.1, hz]⟩

-- ============================================================================
-- SECTION 3: UNIVERSAL ALL-DEGREE GORZ & 5 FLAGSHIP IMAGINARY QUADRATIC FIELDS
-- ============================================================================

/-- **`GRH22c.2b.2` (Universal All-Degree GORZ for ALL Imaginary Quadratic Dedekind Zeta `ζ_{ℚ(√-D)}`):**
    For EVERY odd primitive real Dirichlet character lift `(D, χ, χZ)` (`D ≥ 2`, `χ.IsPrimitive`,
    `χ.Odd`, `χ⁻¹ = χ`, `χ.rootNumber = 1`, `IsRealCharLift D χ χZ`) and EVERY degree `d ≥ 1`:
      `∃ N₀ : ℕ, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ .odd1) d n)`. -/
theorem universal_imaginary_quad_dedekind_all_deg_gorz {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    ∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ .odd1) d n) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hprops := isRealCharLift_props hD2 hlift
  have hqdiv := quadDivisorSum_props hprops.2.1 hprops.2.2.1
  have ht := dedekindQuadExpKernel_tail_log_bounds hD2 hqdiv.1 hqdiv.2
  dsimp only at ht
  obtain ⟨hw₁1, _, hpos, hd1, hd2, hnp, h2lo, h1hi, h2hi, hsl, hsh⟩ := ht
  have hcont_pre : ContinuousOn (fun w => dedekindQuadExpKernel D χZ (2 * w))
      (Set.Icc 0 (max 1 ((1 / 2 : ℝ) * Real.log (12 * Real.sqrt (D : ℝ) / Real.pi)) + 1)) :=
    ((dedekindQuadKernel_odd_eq_exp_and_cont hD2 hprim hodd hinv hroot hlift).2.2.comp
      (continuous_const.mul continuous_id)).continuousOn
  have hgorz := tail_logConcave_expCurvature_kernel_gorz hw₁1
    (by positivity : 0 < (39 / 10 : ℝ) * (2 * Real.pi / Real.sqrt (D : ℝ)))
    (by positivity : 0 < (41 / 20 : ℝ) * (2 * Real.pi / Real.sqrt (D : ℝ)))
    (by positivity : 0 < (42 / 10 : ℝ) * (2 * Real.pi / Real.sqrt (D : ℝ)))
    hcont_pre hpos hd1 hd2 hnp h2lo h1hi h2hi hsl hsh
  intro d hd
  obtain ⟨N₀, hN₀⟩ := hgorz d hd
  refine ⟨N₀, fun n hn => ?_⟩
  refine jensenPoly_hyperbolic_of_geom_scale (c := 2) (lam := 4) (by norm_num) (by norm_num) (fun m => ?_) (hN₀ n hn)
  rw [dedekindQuadJensenGamma_eq_expKernel_moments hD2 hprim hodd hinv hroot hlift m,
    half_scale_even_moment_eq (dedekindQuadExpKernel D χZ) m]; ring

private theorem imagQuad_cert_gorz_and_polya {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hodd : χ.Odd) (hcert : CertifiedNoSiegelZero D χ χZ) :
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ .odd1) d n)) ∧
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ .odd1) d 0)) →
      RiemannHypothesisTarget ∧
      (∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2)) := by
  have hbr := dedekindQuad_polya_bridge_and_jensen_rh_grh hD2 hcert
  simp only [hodd.not_even, ↓reduceIte] at hbr
  exact ⟨universal_imaginary_quad_dedekind_all_deg_gorz hD2 hcert.1 hodd hcert.2.1 hcert.2.2.1 hcert.2.2.2.1, hbr.2.2⟩

/-- **`GRH22c.2b.3` (5 Flagship Tier-A Imaginary Quadratic Fields: All-Degree GORZ + `RH ∧ GRH(χ)`):**
    Simultaneously certifies ALL-DEGREE GORZ AND the unconditional Pólya–Jensen `RH ∧ GRH(χ)` bridge
    for `ℚ(√-3)`, `ℚ(i)` (`d = -4`), `ℚ(√-7)`, `ℚ(√-8)` (`RH-GUARD-13`), and `ℚ(√-11)`. -/
theorem five_flagship_imaginary_quad_dedekind_all_deg_gorz_and_rh_grh :
    letI := fact_prime3; letI := fact_prime7; letI := fact_prime11
    let χZ3 : ℤ → ℤ := fun n => quadraticChar (ZMod 3) (n : ZMod 3)
    let χZ4 : ℤ → ℤ := fun n => ZMod.χ₄ (n : ZMod 4)
    let χZ7 : ℤ → ℤ := fun n => quadraticChar (ZMod 7) (n : ZMod 7)
    let χZ8 : ℤ → ℤ := fun n => ZMod.χ₈' (n : ZMod 8)
    let χZ11 : ℤ → ℤ := fun n => quadraticChar (ZMod 11) (n : ZMod 11)
    ((∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 3 χZ3 .odd1) d n)) ∧
      ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 3 χZ3 .odd1) d 0)) →
        RiemannHypothesisTarget ∧ (∀ s : ℂ, DirichletCharacter.LFunction (oddPrimeQuadCharC 3) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) ∧
    ((∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 4 χZ4 .odd1) d n)) ∧
      ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 4 χZ4 .odd1) d 0)) →
        RiemannHypothesisTarget ∧ (∀ s : ℂ, DirichletCharacter.LFunction char4C s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) ∧
    ((∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 7 χZ7 .odd1) d n)) ∧
      ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 7 χZ7 .odd1) d 0)) →
        RiemannHypothesisTarget ∧ (∀ s : ℂ, DirichletCharacter.LFunction (oddPrimeQuadCharC 7) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) ∧
    ((∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 8 χZ8 .odd1) d n)) ∧
      ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 8 χZ8 .odd1) d 0)) →
        RiemannHypothesisTarget ∧ (∀ s : ℂ, DirichletCharacter.LFunction char8OddC s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) ∧
    ((∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 11 χZ11 .odd1) d n)) ∧
      ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 11 χZ11 .odd1) d 0)) →
        RiemannHypothesisTarget ∧ (∀ s : ℂ, DirichletCharacter.LFunction (oddPrimeQuadCharC 11) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) := by
  have := fact_prime3; have := fact_prime7; have := fact_prime11
  have h7 := certified_tierA_seven_fundamental_discriminants
  have h3p := oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)
  have h7p := oddPrimeQuadCharC_primitive_and_lift 7 (by norm_num)
  have h11p := oddPrimeQuadCharC_primitive_and_lift 11 (by norm_num)
  have h48 := char4_char8_primitive_and_lifts
  exact ⟨imagQuad_cert_gorz_and_polya (by norm_num) (h3p.2.2.2.1 (by norm_num)) h7.1,
    imagQuad_cert_gorz_and_polya (by norm_num) h48.1.2.2.1 h7.2.1,
    imagQuad_cert_gorz_and_polya (by norm_num) (h7p.2.2.2.1 (by norm_num)) h7.2.2.1,
    imagQuad_cert_gorz_and_polya (by norm_num) h48.2.2.2.2.1 h7.2.2.2.1,
    imagQuad_cert_gorz_and_polya (by norm_num) (h11p.2.2.2.1 (by norm_num)) h7.2.2.2.2.1⟩

end

#print axioms dedekindQuadJensenGamma_eq_expKernel_moments
#print axioms universal_imaginary_quad_dedekind_all_deg_gorz
#print axioms five_flagship_imaginary_quad_dedekind_all_deg_gorz_and_rh_grh

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindAllDegGORZTheorem
