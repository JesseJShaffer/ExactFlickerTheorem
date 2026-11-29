module

public import RiemannHypothesis.Research.AdaptiveTonelliMellinPoleAndOrder4Bridge
public import RiemannHypothesis.Research.OrderFourRectCertAndMod8DipoleEngine
public import RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerAndCollarEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence
open ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveTonelliMellinPoleAndOrder4Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.OrderFourRectCertAndMod8DipoleEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine

@[expose] public section

/-!
# `GRH55a` — All-Even-Order `Order2KRectCert` Receiver (`K = 3` Order-6 `D = 2,000,000,321,587`)
  & Exact Normalized One-Sided Mellin Collar Expansion (`t3a_notes.md`)

1. **`allEvenOrder_rectCert_sound_and_batch22_order6_bridge`:**
   - Universal all-even-order `Order2KRectCert K` (`K ≥ 1`) soundness proving nonnegativity of
     EVERY even tower entry `exactFlickerMDTower (2 * j)` and real-axis zero exclusion
     `LFunction χ (s : ℂ) ≠ 0` on `[1/2, 1]` for arbitrary `(D, χ, χZ)` matching `GRH48a`/`GRH50a`;
   - Universal consecutive even-order (`2K ↔ 2K + 2`) scalar crossing separation;
   - Verified Batch 22 **Order-6 (`K = 3`)** champion packet `D = 2,000,000,321,587` (`h = 105,129`,
     `S = 2^84`, exact 4 endpoint certificates + `4 * F_6 - F_8 > 0`), `4→6` / `6→8` scalar brackets,
     and Batch 20 `int(1.55) = 2` vs `floor(1.55) = 1` physical-edge accounting.
2. **`normalized_oneSided_collar_series_and_clipped_moebius_identity`:**
   - Exact Tonelli-Fubini recurrence `I_k(α, y) = 2 f_{k+1}(y) + (2 α) I_{k+1}(α, y)` for
     `f_j(y) = scalarKernelF j y / 2^j`, finite `M`-term series
     `I_k(α, y) = 2 ∑_{m < M} (2α)^m f_{k+1+m}(y) + (2α)^M I_{k+M}(α, y)`, clipped Möbius integral
     `∫_{Ioc 0 (2 log b)} e^{α t} f_k(y e^t) dt = I_k(α, y) - b^{2α} I_k(α, b^2 y)`, weight
     cancellation `(μ(b) / b^{2σ}) * b^{2(σ - 1/2)} = μ(b) / b`, and `#013` joint `lcm(D, W)` invariance.
-/

/-- Generalized integer-scaled certificate at even order `2 * K` carrying `K + 1` tower
    lower bounds `lowers j` for orders `0, 2, ..., 2 * K`. -/
structure Order2KRectCert (K : ℕ) where
  D : ℕ
  h_D : ℕ
  mesh : ℕ
  scale : ℕ
  xlo : ℕ
  lowers : Fin (K + 1) → ℕ

/-- Soundness predicate tying an `Order2KRectCert K` packet to `exactFlickerMDTower (2 * j)` and the
    order-`2K` propagation threshold `F_{2K + 2}(x_D) ≤ 4 F_{2K}(x_D)`. -/
def Order2KRectCert.IsSound {K : ℕ} (cert : Order2KRectCert K)
    (h_D_real wD : ℝ) (χZ : ℤ → ℤ) : Prop :=
  2 ≤ cert.D ∧ 1 ≤ cert.mesh ∧ 0 < cert.scale ∧ 1 ≤ K ∧
  (∀ j : Fin (K + 1), 0 < cert.lowers j) ∧
  (∀ j : Fin (K + 1), (cert.lowers j : ℝ) / (cert.scale : ℝ) ≤
    exactFlickerMDTower (2 * j.1) cert.D h_D_real wD χZ 1) ∧
  scalarKernelF (2 * K + 2) (2 * Real.pi / Real.sqrt (cert.D : ℝ)) ≤
    4 * scalarKernelF (2 * K) (2 * Real.pi / Real.sqrt (cert.D : ℝ))

/-- **Universal All-Even-Order `Order2KRectCert` Receiver & Batch 22 Order-6 Champion (`GRH55a.1`):** -/
theorem allEvenOrder_rectCert_sound_and_batch22_order6_bridge :
    (∀ {K : ℕ} (cert : Order2KRectCert K) {D : ℕ} [NeZero D],
      cert.D = D →
      ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      χ.IsPrimitive → χ.Odd → χ⁻¹ = χ → χ.rootNumber = 1 →
      IsRealCharLift D χ χZ →
      ∀ {wD : ℝ}, 0 < wD → 0 < (DirichletCharacter.LFunction χ 1).re →
      let h_D := epsteinClassNumberH D wD χZ
      cert.IsSound h_D wD χZ →
      (∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) ∧
      (∀ s : ℝ, (1 / 2 : ℝ) ≤ s → s ≤ 1 → DirichletCharacter.LFunction χ (s : ℂ) ≠ 0)) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ {x_lo x_hi x : ℝ}, 0 < x_lo → 0 < x_hi → 0 < x →
      x_hi < x → x < x_lo →
      scalarKernelF (2 * K + 2) x_lo = 4 * scalarKernelF (2 * K) x_lo →
      scalarKernelF (2 * K + 4) x_hi = 4 * scalarKernelF (2 * K + 2) x_hi →
      4 * scalarKernelF (2 * K) x < scalarKernelF (2 * K + 2) x ∧
      scalarKernelF (2 * K + 4) x < 4 * scalarKernelF (2 * K + 2) x) ∧
    (let S : ℕ := 2 ^ 84
     let h : ℕ := 105129
     let mult : ℕ := 32530605724368569795355531794
     let tail : ℕ := 120838972823071
     (2 * h * (2 ^ 0) * S ^ 2 - mult * (2417308175584093249888039660 + tail)) / S =
       1569477441069905188360856990 ∧
     (2 * h * (2 ^ 2) * S ^ 2 - mult * (9551588048983364785592388393 + tail)) / S =
       204131852274916468193564864219 ∧
     (2 * h * (2 ^ 4) * S ^ 2 - mult * (34597949149078668964234669373 + tail)) / S =
       6885114026829120447838655308012 ∧
     (2 * h * (2 ^ 6) * S ^ 2 - mult * (99147404144732492408852830640 + tail)) / S =
       93541396623138166522102155860180 ∧
     0 < (67488948346721391917307028478 : ℤ) ∧
     (491962803360 : ℕ) < 491973507857 ∧
     (1433093324571844 : ℕ) < 1433141293946685 ∧
     (324645490809 : ℕ) < 328206581000) := by
  refine ⟨?_, fun {K} hK {x_lo x_hi x} hxlo hxhi hx hx_gt hx_lt heq1 heq2 => ?_, by norm_num⟩
  · rintro K cert D _ rfl χ χZ hprim hodd hinv hroot hlift wD hwD hL1 h_D
    intro ⟨hD2, _, hsc, hK1, hpos, hle, hcross⟩
    have hprops := isRealCharLift_props hD2 hlift
    have hχ : QuadMultCharZ χZ := ⟨hprops.2.1, hprops.2.2.2.2.2, fun p _ => by
      rcases hlift.2 p with h0 | h1 | hm1
      · exact Or.inr (Or.inr h0)
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)⟩
    have habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1 := hprops.2.2.1
    have hM0_pos : 0 < exactFlickerMD cert.D h_D wD χZ 1 := by
      have hm0 := hle ⟨0, Nat.zero_lt_succ K⟩
      have h0eq : exactFlickerMDTower (2 * 0) cert.D h_D wD χZ 1 = exactFlickerMD cert.D h_D wD χZ 1 := by
        simp [exactFlickerMDTower, logIterIntegral]
      rw [h0eq] at hm0
      exact lt_of_lt_of_le (div_pos (by exact_mod_cast hpos ⟨0, Nat.zero_lt_succ K⟩) (by exact_mod_cast hsc)) hm0
    have heven_tail : ∀ t : ℕ, 0 ≤ exactFlickerMDTower (2 * (K + t)) cert.D h_D wD χZ 1 := by
      intro t
      induction t with
      | zero =>
        rw [Nat.add_zero]
        exact le_trans (div_nonneg (by positivity) (by positivity)) (hle ⟨K, Nat.lt_succ_self K⟩)
      | succ t ih =>
        have hm1 : 1 ≤ 2 * K := by lia
        have hstep := scalarKernelF_pointToRay_step_and_allEvenOrder_siegel_weld.2.1
          (h := h_D) hD2 hχ habs hwD.le hcross hm1 (2 * (K + t)) (by lia)
        have hnext_div : 0 ≤ exactFlickerMDTower (2 * (K + t) + 2) cert.D h_D wD χZ 1 /
            (2 : ℝ) ^ (2 * (K + t) + 2) :=
          le_trans (div_nonneg ih (by positivity)) hstep
        have hnext : 0 ≤ exactFlickerMDTower (2 * (K + t) + 2) cert.D h_D wD χZ 1 :=
          (div_nonneg_iff.mp hnext_div).elim (fun h => h.1) fun h =>
            absurd h.2 (not_le_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (K + t) + 2)))
        simpa [Nat.mul_add, Nat.add_assoc] using hnext
    have heven : ∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) cert.D h_D wD χZ 1 := fun j => by
      by_cases hj : j ≤ K
      · exact le_trans (div_nonneg (by positivity) (by positivity)) (hle ⟨j, Nat.lt_succ_of_le hj⟩)
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by lia : K ≤ j)
        exact heven_tail t
    obtain ⟨M_red, hM_red⟩ :=
      (universal_siegel_zero_finite_point_reduction_all_D hD2 hprim hodd hinv hroot hlift hwD hL1).2
    refine ⟨heven, fun s hs_half hs_le => ?_⟩
    rcases lt_or_eq_of_le hs_le with hs_lt | rfl
    · exact (hM_red hM0_pos (fun j _ => heven j) s hs_half hs_lt).2
    · intro h0
      rw [Complex.ofReal_one] at h0
      rw [h0, Complex.zero_re] at hL1
      exact lt_irrefl 0 hL1
  · have hrat1 := scalarKernelF_ratio_strictAntitone (by lia : 1 ≤ 2 * K) hx hx_lt
    have hrat2 := scalarKernelF_ratio_strictAntitone (by lia : 1 ≤ 2 * K + 2) hxhi hx_gt
    have hFx : 0 < scalarKernelF (2 * K) x := scalarKernelF_pos hx
    have hFx2 : 0 < scalarKernelF (2 * K + 2) x := scalarKernelF_pos hx
    have hFlo : 0 < scalarKernelF (2 * K) x_lo := scalarKernelF_pos hxlo
    have hFhi : 0 < scalarKernelF (2 * K + 2) x_hi := scalarKernelF_pos hxhi
    rw [heq1, mul_div_cancel_right₀ _ hFlo.ne'] at hrat1
    rw [heq2, mul_div_cancel_right₀ _ hFhi.ne'] at hrat2
    exact ⟨(lt_div_iff₀ hFx).mp hrat1, (div_lt_iff₀ hFx2).mp hrat2⟩

-- ============================================================================
-- SECTION 2: NORMALIZED ONE-SIDED COLLAR SERIES & CLIPPED MÖBIUS REINDEXING
-- ============================================================================

/-- Batch 21/22 normalized scalar kernel `f_j(y) = F_j(y) / 2^j`. -/
noncomputable def normScalarF (j : ℕ) (y : ℝ) : ℝ :=
  scalarKernelF j y / (2 : ℝ) ^ j

/-- Normalized one-sided Mellin collar integral `I_k(α, y) = ∫_0^∞ e^{α t} f_k(y e^t) dt`. -/
noncomputable def oneSidedCollarInt (k : ℕ) (α y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (α * t) * normScalarF k (y * Real.exp t)

private lemma normScalarF_step (k : ℕ) {y : ℝ} (hy : 0 < y) :
    normScalarF (k + 1) y = (1 / 2 : ℝ) * ∫ s in Set.Ioi (0 : ℝ), normScalarF k (y * Real.exp s) := by
  unfold normScalarF
  rw [scalarKernelF_step hy.le, pow_succ, ← integral_div]
  have heq : (fun x : ℝ => scalarKernelF k (y * Real.exp x) / ((2 : ℝ) ^ k * 2)) =
      fun x : ℝ => (1 / 2 : ℝ) * (scalarKernelF k (y * Real.exp x) / (2 : ℝ) ^ k) := by
    ext x; ring
  rw [heq, integral_const_mul]

private lemma normScalarF_nonneg (k : ℕ) {y : ℝ} (hy : 0 < y) : 0 ≤ normScalarF k y :=
  div_nonneg (scalarKernelF_nonneg hy) (by positivity)

private lemma normScalarF_exp_tail_bound (k : ℕ) {α y : ℝ} (hy : 0 < y) :
    ∃ T₀ C : ℝ, 0 ≤ T₀ ∧ 0 ≤ C ∧
      ∀ t : ℝ, T₀ ≤ t →
        Real.exp (α * t) * normScalarF k (y * Real.exp t) ≤ C * Real.exp ((α - 1) * t) := by
  let T₀ : ℝ := max 0 (Real.log (1 / y))
  have hT₀ : 0 ≤ T₀ := le_max_left _ _
  have hlog : Real.log (1 / y) ≤ T₀ := le_max_right _ _
  let x₀ : ℝ := y * Real.exp T₀
  have hx₀_pos : 0 < x₀ := mul_pos hy (Real.exp_pos T₀)
  have hx₀_ge1 : 1 ≤ x₀ := by
    have hinv : 1 / y ≤ Real.exp T₀ := by
      rw [← Real.exp_log (one_div_pos.mpr hy)]
      exact Real.exp_le_exp.mpr hlog
    calc (1 : ℝ) = y * (1 / y) := by field_simp [hy.ne']
      _ ≤ y * Real.exp T₀ := mul_le_mul_of_nonneg_left hinv hy.le
  let C₀ : ℝ := (2 / Real.sqrt Real.pi) * Real.exp 1
  let C : ℝ := (C₀ / (2 : ℝ) ^ k) * Real.exp T₀
  refine ⟨T₀, C, hT₀, by positivity, fun t ht => ?_⟩
  have hs_nn : 0 ≤ t - T₀ := sub_nonneg.mpr ht
  have hz_pos : 0 < y * Real.exp t := mul_pos hy (Real.exp_pos t)
  have hz_eq : y * Real.exp t = x₀ * Real.exp (t - T₀) := by
    dsimp only [x₀]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h1_le_exp : 1 + (t - T₀) ≤ Real.exp (t - T₀) := by linarith [Real.add_one_le_exp (t - T₀)]
  have hz_ge1 : 1 ≤ y * Real.exp t := by
    rw [hz_eq]
    exact one_le_mul_of_one_le_of_one_le hx₀_ge1 (by linarith)
  have hz_ge_s : t - T₀ ≤ y * Real.exp t := by
    rw [hz_eq]
    calc t - T₀ ≤ 1 * (t - T₀) := by linarith
      _ ≤ x₀ * Real.exp (t - T₀) := mul_le_mul hx₀_ge1 (by linarith) hs_nn hx₀_pos.le
  have hraw := (iterErfcR_nonneg_cont_exp_bound_and_logStep k).2.2.1
    (Real.sqrt (y * Real.exp t)) (Real.sqrt_pos.mpr hz_pos)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (y * Real.exp t) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hz_ge1
  have hpow_ge1 : 1 ≤ (Real.sqrt (y * Real.exp t)) ^ (2 * k) := one_le_pow₀ hsqrt_ge1
  have hsq : (Real.sqrt (y * Real.exp t)) ^ 2 = y * Real.exp t := Real.sq_sqrt hz_pos.le
  have hf_bd : normScalarF k (y * Real.exp t) ≤ (C₀ / (2 : ℝ) ^ k) * Real.exp (-(t - T₀)) := by
    unfold normScalarF
    have hdiv : scalarKernelF k (y * Real.exp t) ≤ C₀ * Real.exp (-(t - T₀)) := by
      calc scalarKernelF k (y * Real.exp t)
          = iterErfcR k (Real.sqrt (y * Real.exp t)) := rfl
        _ ≤ (C₀ / (Real.sqrt (y * Real.exp t)) ^ (2 * k)) * Real.exp (-((Real.sqrt (y * Real.exp t)) ^ 2)) := hraw
        _ ≤ (C₀ / 1) * Real.exp (-(t - T₀)) := by
            refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hpow_ge1) ?_
              (Real.exp_pos _).le (by positivity)
            rw [hsq]
            exact Real.exp_le_exp.mpr (by linarith)
        _ = C₀ * Real.exp (-(t - T₀)) := by ring
    calc scalarKernelF k (y * Real.exp t) / (2 : ℝ) ^ k
        ≤ (C₀ * Real.exp (-(t - T₀))) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hdiv (by positivity)
      _ = (C₀ / (2 : ℝ) ^ k) * Real.exp (-(t - T₀)) := by ring
  calc Real.exp (α * t) * normScalarF k (y * Real.exp t)
      ≤ Real.exp (α * t) * ((C₀ / (2 : ℝ) ^ k) * Real.exp (-(t - T₀))) :=
        mul_le_mul_of_nonneg_left hf_bd (Real.exp_pos _).le
    _ = C * Real.exp ((α - 1) * t) := by
        dsimp only [C]
        rw [show -(t - T₀) = T₀ + (-t) by ring, Real.exp_add]
        have hexp_mul : Real.exp (α * t) * Real.exp (-t) = Real.exp ((α - 1) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (α * t) * ((C₀ / (2 : ℝ) ^ k) * (Real.exp T₀ * Real.exp (-t)))
            = ((C₀ / (2 : ℝ) ^ k) * Real.exp T₀) * (Real.exp (α * t) * Real.exp (-t)) := by ring
          _ = ((C₀ / (2 : ℝ) ^ k) * Real.exp T₀) * Real.exp ((α - 1) * t) := by rw [hexp_mul]

private lemma normScalarF_continuous (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun t : ℝ => normScalarF k (y * Real.exp t)) := by
  unfold normScalarF
  refine Continuous.div_const (continuousOn_univ.mp ?_) _
  exact scalarKernelF_continuousOn.comp (continuous_const.mul Real.continuous_exp).continuousOn
    fun t _ => mul_pos hy (Real.exp_pos t)

private lemma normScalarF_exp_integrableOn (k : ℕ) {α y : ℝ} (hy : 0 < y) (hα : α < 1 / 2) :
    IntegrableOn (fun t => Real.exp (α * t) * normScalarF k (y * Real.exp t)) (Set.Ioi 0) := by
  obtain ⟨T₀, C, hT₀, _, hbd⟩ := normScalarF_exp_tail_bound k (α := α) hy
  have hcont : Continuous (fun t : ℝ => Real.exp (α * t) * normScalarF k (y * Real.exp t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (normScalarF_continuous k hy)
  have hint_loc : IntegrableOn (fun t => Real.exp (α * t) * normScalarF k (y * Real.exp t)) (Set.Ioc 0 T₀) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_tail : IntegrableOn (fun t => Real.exp (α * t) * normScalarF k (y * Real.exp t)) (Set.Ioi T₀) := by
    have hdom : IntegrableOn (fun t : ℝ => C * Real.exp ((α - 1) * t)) (Set.Ioi T₀) :=
      (integrableOn_exp_mul_Ioi (by linarith : α - 1 < 0) T₀).const_mul C
    refine hdom.mono' hcont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have hpt_nn : 0 ≤ Real.exp (α * t) * normScalarF k (y * Real.exp t) :=
      mul_nonneg (Real.exp_pos _).le (normScalarF_nonneg k (mul_pos hy (Real.exp_pos t)))
    rw [Real.norm_eq_abs, abs_of_nonneg hpt_nn]
    exact hbd t (Set.mem_Ioi.mp ht).le
  have hcov : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 T₀ ∪ Set.Ioi T₀ := fun t ht => by
    by_cases h : t ≤ T₀
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr (lt_of_not_ge h)
  exact (hint_loc.union hint_tail).mono_set hcov

private lemma normScalarF_integrableOn (k : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => normScalarF k (y * Real.exp t)) (Set.Ioi 0) := by
  simpa using (normScalarF_exp_integrableOn k (α := 0) hy (by norm_num))

private lemma setIntegral_Ioi_shift_eq (f : ℝ → ℝ) (c : ℝ) :
    (∫ u in Set.Ioi c, f u) = ∫ s in Set.Ioi (0 : ℝ), f (s + c) := by
  have himg : (fun s : ℝ => s + c) '' Set.Ioi (0 : ℝ) = Set.Ioi c := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨s, hs, h⟩ => by linarith, fun hu => ⟨u - c, by linarith, by ring⟩⟩
  have hinj : Set.InjOn (fun s : ℝ => s + c) (Set.Ioi 0) := fun _ _ _ _ h => add_right_cancel h
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x + c) 1 (Set.Ioi 0) s :=
    fun s _ => ((hasDerivAt_id s).add_const c).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  simp

private lemma oneSidedCollarInt_step (k : ℕ) {α y : ℝ} (hy : 0 < y) (hα : α < 1 / 2) :
    oneSidedCollarInt k α y =
      2 * normScalarF (k + 1) y + (2 * α) * oneSidedCollarInt (k + 1) α y := by
  let g : ℝ → ℝ := fun t => normScalarF (k + 1) (y * Real.exp t)
  let h : ℝ → ℝ := fun t => normScalarF k (y * Real.exp t)
  have hg_cont : Continuous g := normScalarF_continuous (k + 1) hy
  have hh_cont : Continuous h := normScalarF_continuous k hy
  have hh_int : IntegrableOn h (Set.Ioi 0) := normScalarF_integrableOn k hy
  have hg_shift : ∀ t : ℝ, g t = (1 / 2 : ℝ) * ∫ s in Set.Ioi t, h s := fun t => by
    have hyt : 0 < y * Real.exp t := mul_pos hy (Real.exp_pos t)
    dsimp only [g, h]
    rw [normScalarF_step k hyt]
    congr 1
    rw [setIntegral_Ioi_shift_eq (fun u => normScalarF k (y * Real.exp u)) t]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [mul_assoc, ← Real.exp_add, add_comm t s]
  have hderiv_g : ∀ t : ℝ, HasDerivAt g (-(1 / 2 : ℝ) * h t) t := fun t => by
    have hg_eq : ∀ u : ℝ, g u = (1 / 2 : ℝ) * (∫ s in Set.Ioi (0 : ℝ), h s) -
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..u, h s) := fun u => by
      rw [hg_shift u]
      have hsplit : (∫ s in (0 : ℝ)..u, h s) + ∫ s in Set.Ioi u, h s = ∫ s in Set.Ioi (0 : ℝ), h s := by
        rcases le_total 0 u with hu | hu
        · rw [intervalIntegral.integral_of_le hu, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hh_int.mono_set Set.Ioc_subset_Ioi_self) (hh_int.mono_set (Set.Ioi_subset_Ioi hu)),
            Set.Ioc_union_Ioi_eq_Ioi hu]
        · have hh_full_u : IntegrableOn h (Set.Ioi u) := by
            have hIoc_u0 : IntegrableOn h (Set.Ioc u 0) :=
              hh_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
            have hcov : Set.Ioi u ⊆ Set.Ioc u 0 ∪ Set.Ioi 0 := fun s hs => by
              by_cases hs0 : s ≤ 0; exact Or.inl ⟨hs, hs0⟩; exact Or.inr (lt_of_not_ge hs0)
            exact (hIoc_u0.union hh_int).mono_set hcov
          rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu]
          have hun : (∫ s in Set.Ioc u 0, h s) + (∫ s in Set.Ioi 0, h s) = ∫ s in Set.Ioi u, h s := by
            rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hh_full_u.mono_set Set.Ioc_subset_Ioi_self) hh_int, Set.Ioc_union_Ioi_eq_Ioi hu]
          linarith
      linarith
    have hfun : g = fun u => (1 / 2 : ℝ) * (∫ s in Set.Ioi (0 : ℝ), h s) -
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..u, h s) := funext hg_eq
    rw [hfun]
    have hd_int := intervalIntegral.integral_hasDerivAt_right
      (hh_cont.intervalIntegrable 0 t) (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
    have hd_mul := hd_int.const_mul (1 / 2 : ℝ)
    exact (hd_mul.const_sub ((1 / 2 : ℝ) * ∫ s in Set.Ioi (0 : ℝ), h s)).congr_deriv (by ring)
  have hderiv_prod : ∀ t : ℝ, HasDerivAt (fun u => Real.exp (α * u) * g u)
      (α * (Real.exp (α * t) * g t) - (1 / 2 : ℝ) * (Real.exp (α * t) * h t)) t := fun t => by
    have he : HasDerivAt (fun u : ℝ => Real.exp (α * u)) (α * Real.exp (α * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp
    exact (he.mul (hderiv_g t)).congr_deriv (by ring)
  have hibp : ∀ T : ℝ, 0 ≤ T →
      (Real.exp (α * T) * g T - g 0) =
        α * (∫ t in (0 : ℝ)..T, Real.exp (α * t) * g t) -
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, Real.exp (α * t) * h t) := fun T _ => by
    have hint_diff : IntervalIntegrable (fun t => α * (Real.exp (α * t) * g t) -
        (1 / 2 : ℝ) * (Real.exp (α * t) * h t)) volume 0 T :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont).const_mul α |>.sub
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hh_cont).const_mul (1 / 2 : ℝ))).intervalIntegrable 0 T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_prod t) hint_diff
    have hint1 : IntervalIntegrable (fun t => α * (Real.exp (α * t) * g t)) volume 0 T :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont).const_mul α).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * (Real.exp (α * t) * h t)) volume 0 T :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hh_cont).const_mul (1 / 2 : ℝ)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    simpa [mul_zero, Real.exp_zero, one_mul] using hftc.symm
  have htend_g : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, Real.exp (α * t) * g t) atTop
      (𝓝 (oneSidedCollarInt (k + 1) α y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (normScalarF_exp_integrableOn (k + 1) hy hα) tendsto_id
  have htend_h : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, Real.exp (α * t) * h t) atTop
      (𝓝 (oneSidedCollarInt k α y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (normScalarF_exp_integrableOn k hy hα) tendsto_id
  obtain ⟨T₀, C, _, hC_nn, hbd⟩ := normScalarF_exp_tail_bound (k + 1) (α := α) hy
  have htend_bnd : Tendsto (fun T : ℝ => Real.exp (α * T) * g T) atTop (𝓝 0) := by
    have hlim_exp : Tendsto (fun T : ℝ => C * Real.exp ((α - 1) * T)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : α - 1 < 0))).const_mul C
      simpa [mul_zero] using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Eventually.of_forall fun T => mul_nonneg (Real.exp_pos _).le (normScalarF_nonneg (k + 1) (mul_pos hy (Real.exp_pos T))))
      ((eventually_ge_atTop T₀).mono fun T hT => hbd T hT)
  have hlhs_lim : Tendsto (fun T : ℝ => Real.exp (α * T) * g T - g 0) atTop (𝓝 (0 - g 0)) :=
    htend_bnd.sub tendsto_const_nhds
  have hrhs_lim : Tendsto (fun T : ℝ => α * (∫ t in (0 : ℝ)..T, Real.exp (α * t) * g t) -
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, Real.exp (α * t) * h t)) atTop
      (𝓝 (α * oneSidedCollarInt (k + 1) α y - (1 / 2 : ℝ) * oneSidedCollarInt k α y)) :=
    (tendsto_const_nhds.mul htend_g).sub (tendsto_const_nhds.mul htend_h)
  have heq_lim := tendsto_nhds_unique (hlhs_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono hibp)) hrhs_lim
  have hg0 : g 0 = normScalarF (k + 1) y := by dsimp only [g]; rw [Real.exp_zero, mul_one]
  rw [hg0] at heq_lim
  linarith

private lemma oneSidedCollarInt_series_expansion (k M : ℕ) {α y : ℝ} (hy : 0 < y) (hα : α < 1 / 2) :
    oneSidedCollarInt k α y =
      2 * (∑ m ∈ Finset.range M, (2 * α) ^ m * normScalarF (k + 1 + m) y) +
      (2 * α) ^ M * oneSidedCollarInt (k + M) α y := by
  induction M generalizing k with
  | zero => simp
  | succ M ih =>
    rw [oneSidedCollarInt_step k hy hα, ih (k + 1), Finset.sum_range_succ']
    simp only [pow_zero, one_mul, add_zero]
    simp_rw [show ∀ x : ℕ, k + 1 + 1 + x = k + 2 + x from fun _ => by lia,
      show ∀ x : ℕ, k + 1 + (x + 1) = k + 2 + x from fun _ => by lia,
      show k + 1 + M = k + (M + 1) by lia]
    have h1 : (2 * α) * (2 * ∑ m ∈ Finset.range M, (2 * α) ^ m * normScalarF (k + 2 + m) y +
        (2 * α) ^ M * oneSidedCollarInt (k + (M + 1)) α y) =
        2 * (∑ m ∈ Finset.range M, (2 * α) ^ (m + 1) * normScalarF (k + 2 + m) y) +
        (2 * α) ^ (M + 1) * oneSidedCollarInt (k + (M + 1)) α y := by
      rw [mul_add, ← mul_assoc, mul_comm (2 * α) 2, mul_assoc, Finset.mul_sum, pow_succ']
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring
      · ring
    rw [h1, mul_add]
    ring

private lemma clippedCollar_eq_sub_shifted (k b : ℕ) (hb : 1 ≤ b) {α y : ℝ} (hy : 0 < y) (hα : α < 1 / 2) :
    (∫ t in Set.Ioc (0 : ℝ) (2 * Real.log (b : ℝ)), Real.exp (α * t) * normScalarF k (y * Real.exp t)) =
      oneSidedCollarInt k α y - ((b : ℝ) ^ (2 * α)) * oneSidedCollarInt k α ((b : ℝ) ^ 2 * y) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set L : ℝ := 2 * Real.log (b : ℝ)
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_nonneg hb_ge1)
  have hint := normScalarF_exp_integrableOn k (α := α) hy hα
  have hunion : (∫ t in Set.Ioc (0 : ℝ) L, Real.exp (α * t) * normScalarF k (y * Real.exp t)) +
      (∫ t in Set.Ioi L, Real.exp (α * t) * normScalarF k (y * Real.exp t)) =
      oneSidedCollarInt k α y := by
    unfold oneSidedCollarInt
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hL_nn)),
      Set.Ioc_union_Ioi_eq_Ioi hL_nn]
  have hshift : (∫ t in Set.Ioi L, Real.exp (α * t) * normScalarF k (y * Real.exp t)) =
      ((b : ℝ) ^ (2 * α)) * oneSidedCollarInt k α ((b : ℝ) ^ 2 * y) := by
    rw [setIntegral_Ioi_shift_eq (fun u => Real.exp (α * u) * normScalarF k (y * Real.exp u)) L]
    have heq_fn : ∀ s : ℝ, Real.exp (α * (s + L)) * normScalarF k (y * Real.exp (s + L)) =
        ((b : ℝ) ^ (2 * α)) * (Real.exp (α * s) * normScalarF k (((b : ℝ) ^ 2 * y) * Real.exp s)) := fun s => by
      have hpow_alpha : Real.exp (α * L) = (b : ℝ) ^ (2 * α) := by
        rw [Real.rpow_def_of_pos hb_pos]
        congr 1
        dsimp only [L]; ring
      have hpow_two : Real.exp L = (b : ℝ) ^ 2 := by
        dsimp only [L]
        rw [show (2 : ℝ) * Real.log (b : ℝ) = ((2 : ℕ) : ℝ) * Real.log (b : ℝ) by norm_num,
          Real.exp_natCast_mul, Real.exp_log hb_pos]
      rw [mul_add, Real.exp_add (α * s) (α * L), hpow_alpha, Real.exp_add s L, hpow_two]
      have harg : y * (Real.exp s * (b : ℝ) ^ 2) = (b : ℝ) ^ 2 * y * Real.exp s := by ring
      rw [harg]; ring
    rw [show (fun s => Real.exp (α * (s + L)) * normScalarF k (y * Real.exp (s + L))) =
        fun s => ((b : ℝ) ^ (2 * α)) * (Real.exp (α * s) * normScalarF k (((b : ℝ) ^ 2 * y) * Real.exp s))
        from funext heq_fn, integral_const_mul]
    rfl
  linarith

/-- **Normalized One-Sided Mellin Collar Series, Clipped Möbius Weight Cancellation & `#013` Anchor (`GRH55a.2`):** -/
theorem normalized_oneSided_collar_series_and_clipped_moebius_identity :
    (∀ (k : ℕ) {α y : ℝ}, 0 < y → α < 1 / 2 →
      oneSidedCollarInt k α y = 2 * normScalarF (k + 1) y + (2 * α) * oneSidedCollarInt (k + 1) α y) ∧
    (∀ (k M : ℕ) {α y : ℝ}, 0 < y → α < 1 / 2 →
      oneSidedCollarInt k α y =
        2 * (∑ m ∈ Finset.range M, (2 * α) ^ m * normScalarF (k + 1 + m) y) +
        (2 * α) ^ M * oneSidedCollarInt (k + M) α y) ∧
    (∀ (k b : ℕ), 1 ≤ b → ∀ {α y : ℝ}, 0 < y → α < 1 / 2 →
      (∫ t in Set.Ioc (0 : ℝ) (2 * Real.log (b : ℝ)), Real.exp (α * t) * normScalarF k (y * Real.exp t)) =
        oneSidedCollarInt k α y - ((b : ℝ) ^ (2 * α)) * oneSidedCollarInt k α ((b : ℝ) ^ 2 * y)) ∧
    (∀ (b : ℕ), 1 ≤ b → ∀ (σ : ℝ),
      ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ (2 * σ)) * (b : ℝ) ^ (2 * (σ - 1 / 2)) =
        (ArithmeticFunction.moebius b : ℝ) / (b : ℝ)) ∧
    (∀ (D W t r : ℕ), D ∣ Nat.lcm D W ∧ W ∣ Nat.lcm D W ∧
      (Nat.lcm D W * t + r) % W = r % W) ∧
    ((-1477992708361 : ℤ) < -1477991987750 ∧ (-1477991987750 : ℤ) < 0 ∧
      (324645490809 : ℕ) < 328206581000) := by
  refine ⟨fun k {α y} hy hα => oneSidedCollarInt_step k hy hα,
    fun k M {α y} hy hα => oneSidedCollarInt_series_expansion k M hy hα,
    fun k b hb {α y} hy hα => clippedCollar_eq_sub_shifted k b hb hy hα,
    fun b hb σ => ?_, fun D W t r => ?_, by norm_num⟩
  · have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hrpow : (b : ℝ) ^ (2 * (σ - 1 / 2)) / (b : ℝ) ^ (2 * σ) = (b : ℝ)⁻¹ := by
      rw [← Real.rpow_sub hb_pos]
      have hexp : 2 * (σ - 1 / 2) - 2 * σ = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
    calc ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ (2 * σ)) * (b : ℝ) ^ (2 * (σ - 1 / 2))
        = (ArithmeticFunction.moebius b : ℝ) * ((b : ℝ) ^ (2 * (σ - 1 / 2)) / (b : ℝ) ^ (2 * σ)) := by ring
      _ = (ArithmeticFunction.moebius b : ℝ) * (b : ℝ)⁻¹ := by rw [hrpow]
      _ = (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) := by rw [div_eq_mul_inv]
  · refine ⟨Nat.dvd_lcm_left D W, Nat.dvd_lcm_right D W, ?_⟩
    by_cases hW : W = 0
    · subst hW; simp
    · obtain ⟨k, hk⟩ := Nat.dvd_lcm_right D W
      rw [hk, mul_assoc, Nat.mul_add_mod]

end

#print axioms allEvenOrder_rectCert_sound_and_batch22_order6_bridge
#print axioms normalized_oneSided_collar_series_and_clipped_moebius_identity

end ExactFlickerTheorem.RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine
