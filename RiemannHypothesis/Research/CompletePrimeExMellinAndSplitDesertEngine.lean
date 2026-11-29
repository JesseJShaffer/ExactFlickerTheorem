module

public import RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
public import RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset dehydrateNat)
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld

@[expose] public section

/-!
# `GRH44` — Complete Untruncated PrimeEX Mellin Transform `M_D^{PX}(v)` & Split-Desert Collapse

Upgrades `GRH42.3` (finite-`S` PrimeEX) and `GRH43a` (global `r_D^{PX}` Euler product) directly into
the exact untruncated Mellin transform `M_D^{PX}(v) = ∑_{d ≥ 1} (μ(d) / d) M_D(v / d^2)`:

1. **Unconditional Summability (`completePrimeExMD_summable`):** Using `GRH42.1b`'s `O(e^{-x/2})`
   exponential bound on `exactFlickerMD`, the global Möbius sum converges absolutely for all `v > 0`.
2. **Exact Untruncated Series Identity (`completePrimeExMD_eq_exact_series`):**
   Proves `∑' d, μ(d + 1) / (d + 1)^2 = (ζ(2)⁻¹).re` (`= 6 / π^2`) and `1 < (ζ(2)).re` directly from
   `LSeries_zeta_eq_riemannZeta` + Möbius Dirichlet inverse (no external `ZetaValues` import),
   and interchanges the 2D Gaussian-tailed `erfcR` sum to yield:
   `M_D^{PX}(v) = 2 h (ζ(2)⁻¹).re √v - (w_D D^{1/4} / √2) ∑_{n ≥ 1} (r_D^{PX}(n) / √n) erfc(√(2π n / (v √D)))`.
3. **Exact Split-Desert Collapse (`completePrimeExMD_split_desert_collapse`):**
   Whenever every prime `p < P_split` is inert (`χZ p = -1`), every `2 ≤ n < P_split` satisfies
   `r_D^{PX}(n) = 0`, collapsing the entire pre-split tail strictly to the single `n = 1` term!
4. **Tier-(A) Siegel Weld & Honest Tier-(B) `n = 1` Scope Boundary (`RH-GUARD-27`):**
   Welds `M_D^{PX}` to `GRH43a` (`(ζ(s)/ζ(2s)) L(s, χ)`) and `GRH42.1`, and proves that at `λ = 4`
   (`64 π^2 < D`), `L₁ < (ζ(2)).re (√π / 4) erfc(1/2) ≈ 0.34950` forces `M_D^{PX}(8π / √D) < 0` from
   the `n = 1` term alone (explaining why single-integrated `M_D^{PX}` still requires the `M_D^{(2)}`
   iterated tower when `L₁` is small).
-/

-- ============================================================================
-- SECTION 1: DEFINITION & ABSOLUTE SUMMABILITY OF `completePrimeExMD`
-- ============================================================================

/-- **Complete Untruncated PrimeEX Critical-Line Integrated Function `M_D^{PX}(v)`:**
    Applies global Möbius square-inversion `∑_{d ≥ 1} (μ(d)/d) M_D(v / d^2)` (zero finite cutoff `S`). -/
noncomputable def completePrimeExMD (D : ℕ) (h wD : ℝ) (χZ : ℤ → ℤ) (v : ℝ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
    exactFlickerMD D h wD χZ (v / ((d + 1 : ℕ) : ℝ) ^ 2)

private lemma abs_moebius_le_one_real (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, le_refl]
  · simp [ArithmeticFunction.moebius, hsq]

private lemma summable_one_div_succ_sq :
    Summable (fun d : ℕ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) := by
  have hs := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
  simpa only [Function.comp_def, Nat.succ_eq_add_one] using hs

/-- **Absolute Summability of `completePrimeExMD` (`∀ v > 0`):** -/
theorem completePrimeExMD_summable {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) (h wD : ℝ)
    {v : ℝ} (hv : 0 < v) :
    Summable (fun d : ℕ =>
      (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        exactFlickerMD D h wD χZ (v / ((d + 1 : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨K, _, hbd⟩ := (exactFlickerMD_eq_Ioi_integral_and_bound hD2 h1 habs h wD).2.2
  let D₀ : ℕ := Nat.ceil (Real.sqrt v) + 1
  rw [← summable_nat_add_iff D₀]
  have hdom : Summable (fun d : ℕ => (K * Real.sqrt v) * ((1 : ℝ) / ((d + D₀ + 1 : ℕ) : ℝ) ^ 2)) := by
    have hinj : Function.Injective (fun d : ℕ => d + D₀) := fun a b hab => by lia
    exact (summable_one_div_succ_sq.comp_injective hinj).mul_left (K * Real.sqrt v)
  refine Summable.of_norm_bounded hdom fun d => ?_
  set n : ℕ := d + D₀
  have hdn_ge : Real.sqrt v ≤ (n + 1 : ℝ) := by
    have h1' : Real.sqrt v ≤ (Nat.ceil (Real.sqrt v) : ℝ) := Nat.le_ceil _
    have h2' : (Nat.ceil (Real.sqrt v) : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.sqrt v) ≤ d + (Nat.ceil (Real.sqrt v) + 1) + 1 by lia)
    linarith
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsq_ge : v ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← Real.sqrt_le_left hn_pos.le]; exact_mod_cast (by simpa [Nat.cast_add, Nat.cast_one] using hdn_ge)
  set u : ℝ := v / ((n + 1 : ℕ) : ℝ) ^ 2
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_le1 : u ≤ 1 := (div_le_one (sq_pos_of_pos hn_pos)).mpr hsq_ge
  set x : ℝ := Real.log (1 / u)
  have hx_nn : 0 ≤ x := Real.log_nonneg ((one_le_div hu_pos).mpr hu_le1)
  have hexp_x : Real.exp (-x) = u := by
    dsimp only [x]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hu_pos), one_div, inv_inv]
  have hexp_half : Real.exp (-(x / 2)) = Real.sqrt v / ((n + 1 : ℕ) : ℝ) := by
    rw [show -(x / 2) = (-x) / 2 by ring, Real.exp_half, hexp_x]
    dsimp only [u]
    rw [Real.sqrt_div hv.le, Real.sqrt_sq hn_pos.le]
  have hmd_bd : |exactFlickerMD D h wD χZ u| ≤ K * (Real.sqrt v / ((n + 1 : ℕ) : ℝ)) := by
    simpa only [hexp_x, hexp_half] using hbd x hx_nn
  have hmu_le : |(ArithmeticFunction.moebius (n + 1) : ℝ)| ≤ 1 := abs_moebius_le_one_real (n + 1)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn_pos]
  calc (|(ArithmeticFunction.moebius (n + 1) : ℝ)| / ((n + 1 : ℕ) : ℝ)) * |exactFlickerMD D h wD χZ u|
      ≤ (1 / ((n + 1 : ℕ) : ℝ)) * (K * (Real.sqrt v / ((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul (div_le_div_of_nonneg_right hmu_le hn_pos.le) hmd_bd (abs_nonneg _) (by positivity)
    _ = K * Real.sqrt v * ((1 : ℝ) / ((d + D₀ + 1 : ℕ) : ℝ) ^ 2) := by
        dsimp only [n]; push_cast; field_simp

-- ============================================================================
-- SECTION 2: `∑' d, μ(d+1)/(d+1)^2 = (ζ(2)⁻¹).re` & UNTRUNCATED SERIES IDENTITY
-- ============================================================================

/-- **Exact Inverse Zeta(2) Identity:** `∑' d : ℕ, μ(d + 1) / (d + 1)^2 = ((riemannZeta 2)⁻¹).re`,
    along with `1 < (riemannZeta 2).re`, `0 < ((riemannZeta 2)⁻¹).re`, and exact reciprocal law. -/
theorem tsum_moebius_div_sq_eq_inv_zetaTwo :
    (∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) =
      ((riemannZeta 2)⁻¹).re ∧
    1 < (riemannZeta 2).re ∧
    0 < ((riemannZeta 2)⁻¹).re ∧
    ((riemannZeta 2)⁻¹).re * (riemannZeta 2).re = 1 := by
  have hs2 : 1 < (2 : ℂ).re := by simp
  set ζ2R : ℝ := ∑' d : ℕ, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2
  have hζ2_gt1 : 1 < ζ2R := by
    have hsum2 : ∑ d ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 ≤ ζ2R :=
      summable_one_div_succ_sq.sum_le_tsum {0, 1} (fun _ _ => by positivity)
    have h01 : ∑ d ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 = 5 / 4 := by
      rw [Finset.sum_pair (by norm_num)]
      norm_num
    linarith
  have hζ2_eq : riemannZeta 2 = (ζ2R : ℂ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs2, LSeries]
    have hts : (fun d : ℕ => LSeries.term (fun k => ((ArithmeticFunction.zeta k : ℕ) : ℂ)) 2 (d + 1)) =
        fun d : ℕ => (((1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      ext d
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one]
      have hcp : (((d + 1 : ℕ) : ℂ) ^ (2 : ℂ)) = (((d + 1 : ℕ) : ℝ) ^ 2 : ℂ) := by norm_cast
      rw [hcp]
      push_cast; rfl
    have hsum0 : Summable (LSeries.term (fun k => ((ArithmeticFunction.zeta k : ℕ) : ℂ)) 2) :=
      (summable_nat_add_iff 1).mp (by rw [hts]; exact Complex.summable_ofReal.mpr summable_one_div_succ_sq)
    have h0 : LSeries.term (fun k => ((ArithmeticFunction.zeta k : ℕ) : ℂ)) 2 0 = 0 := by simp [LSeries.term]
    rw [hsum0.tsum_eq_zero_add, h0, zero_add, tsum_congr (fun d => congrFun hts d)]
    dsimp only [ζ2R]
    exact Eq.symm (Complex.ofReal_tsum (fun d : ℕ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2))
  have hζ2_re : (riemannZeta 2).re = ζ2R := by rw [hζ2_eq, Complex.ofReal_re]
  have hinv_eq : (riemannZeta 2)⁻¹ = ((ζ2R⁻¹ : ℝ) : ℂ) := by rw [hζ2_eq, ← Complex.ofReal_inv]
  have hinv_re : ((riemannZeta 2)⁻¹).re = ζ2R⁻¹ := by rw [hinv_eq, Complex.ofReal_re]
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs2
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs2] at hmul
  have hL_eq : LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) 2 = (riemannZeta 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have hhts_re :
      (LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) 2).re =
        ∑' d : ℕ, (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
    have hsumR : Summable (fun d : ℕ =>
        (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) := by
      refine Summable.of_norm_bounded summable_one_div_succ_sq fun d => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (((d + 1 : ℕ) : ℝ)))]
      exact div_le_div_of_nonneg_right (abs_moebius_le_one_real (d + 1)) (sq_nonneg _)
    have hts : (fun d : ℕ => LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) 2 (d + 1)) =
        fun d : ℕ => (((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      ext d
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
      have hcp : (((d + 1 : ℕ) : ℂ) ^ (2 : ℂ)) = (((d + 1 : ℕ) : ℝ) ^ 2 : ℂ) := by norm_cast
      rw [hcp]
      push_cast; rfl
    have hsum0 : Summable (LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) 2) :=
      (summable_nat_add_iff 1).mp (by rw [hts]; exact Complex.summable_ofReal.mpr hsumR)
    have hts_c : LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) 2 =
        ∑' d : ℕ, (((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [LSeries, hsum0.tsum_eq_zero_add, tsum_congr (fun d => congrFun hts d)]
      simp [LSeries.term]
    rw [hts_c, Complex.re_tsum (Complex.summable_ofReal.mpr hsumR)]
    exact tsum_congr fun d => Complex.ofReal_re _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hre := congrArg Complex.re hL_eq
    linarith [hre, hhts_re]
  · linarith [hζ2_re, hζ2_gt1]
  · rw [hinv_re]; positivity
  · rw [hinv_re, hζ2_re, inv_mul_cancel₀ (by linarith)]

private lemma erfcR_le_const_mul_exp_neg_sq {a : ℝ} (ha : 0 ≤ a) :
    erfcR a ≤ (2 / Real.sqrt Real.pi) * Real.exp 1 * Real.exp (-(a ^ 2)) := by
  unfold erfcR
  have _ := ha
  have hpi_pos : 0 < 2 / Real.sqrt Real.pi := div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)
  have hsub : (fun y : ℝ => a + y) '' Set.Ioi 0 = Set.Ioi a := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨y, hy, hy_eq⟩ => by linarith, fun ht => ⟨t - a, by linarith, by ring⟩⟩
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (0 : ℝ)) (f := fun y : ℝ => a + y) (f' := fun _ => (1 : ℝ))
    (g := fun t : ℝ => Real.exp (-(t ^ 2))) measurableSet_Ioi
    (fun y _ => ((hasDerivAt_id y).const_add a).hasDerivWithinAt)
    (fun x _ y _ hxy => by linarith)
  rw [hsub] at himg
  have hclean : (∫ y in Set.Ioi (0 : ℝ), |(1 : ℝ)| • Real.exp (-((a + y) ^ 2))) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by simp
  rw [hclean] at himg
  have hdom_int : IntegrableOn (fun y : ℝ => Real.exp (-(a ^ 2)) * Real.exp 1 * Real.exp (-y)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.exp (-(a ^ 2)) * Real.exp 1))
      (fun y _ => by simp only [neg_one_mul, mul_assoc]) measurableSet_Ioi
  have hle_pt : ∀ y ∈ Set.Ioi (0 : ℝ),
      Real.exp (-((a + y) ^ 2)) ≤ Real.exp (-(a ^ 2)) * Real.exp 1 * Real.exp (-y) := fun y hy => by
    have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
    have hexp_ineq : -((a + y) ^ 2) ≤ -(a ^ 2) + (1 - y) := by
      have h1 : 0 ≤ 2 * a * y := by positivity
      have h2 : 0 ≤ (y - 1 / 2) ^ 2 + 3 / 4 := by positivity
      nlinarith
    calc Real.exp (-((a + y) ^ 2))
        ≤ Real.exp (-(a ^ 2) + (1 - y)) := Real.exp_le_exp.mpr hexp_ineq
      _ = Real.exp (-(a ^ 2)) * Real.exp 1 * Real.exp (-y) := by
          rw [Real.exp_add, show (1 - y : ℝ) = 1 + (-y) by ring, Real.exp_add, mul_assoc]
  have hint_shift : IntegrableOn (fun y : ℝ => Real.exp (-((a + y) ^ 2))) (Set.Ioi 0) := by
    refine hdom_int.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
    · exact (Real.continuous_exp.comp ((continuous_const.add continuous_id).pow 2).neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hle_pt y hy
  have hint_le := MeasureTheory.setIntegral_mono_on hint_shift hdom_int measurableSet_Ioi hle_pt
  have heval : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(a ^ 2)) * Real.exp 1 * Real.exp (-y)) =
      Real.exp (-(a ^ 2)) * Real.exp 1 := by
    rw [MeasureTheory.integral_const_mul]
    have hI := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hI' : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y)) = 1 := by simpa using hI
    rw [hI', mul_one]
  calc (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi a, Real.exp (-(t ^ 2))
      = (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi 0, Real.exp (-((a + y) ^ 2)) := by rw [← himg]
    _ ≤ (2 / Real.sqrt Real.pi) * (Real.exp (-(a ^ 2)) * Real.exp 1) :=
        mul_le_mul_of_nonneg_left (le_trans hint_le heval.le) hpi_pos.le
    _ = (2 / Real.sqrt Real.pi) * Real.exp 1 * Real.exp (-(a ^ 2)) := by ring

private lemma abs_epsteinDivisorSum_le {χZ : ℤ → ℤ} (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |(epsteinDivisorSum χZ m : ℝ)| ≤ (m : ℝ) := by
  unfold epsteinDivisorSum
  push_cast
  calc |∑ d ∈ m.divisors, (χZ (d : ℤ) : ℝ)|
      ≤ ∑ d ∈ m.divisors, |(χZ (d : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ => habs (d : ℤ)
    _ = (m.divisors.card : ℝ) := by simp
    _ ≤ (m : ℝ) := by
        exact_mod_cast (by
          have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm,
              Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1⟩
          simpa using Finset.card_le_card hsub)

private lemma abs_completePrimeExEpsteinSum_le {χZ : ℤ → ℤ} (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    |(completePrimeExEpsteinSum χZ n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  unfold completePrimeExEpsteinSum
  push_cast
  calc |∑ d ∈ n.divisors, if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) *
          (epsteinDivisorSum χZ (n / d ^ 2) : ℝ) else 0|
      ≤ ∑ d ∈ n.divisors, |if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) *
          (epsteinDivisorSum χZ (n / d ^ 2) : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (n : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        split_ifs with hd2
        · have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
          have hq1 : 1 ≤ n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hn hd2) (pow_pos hd1 2)
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| * |(epsteinDivisorSum χZ (n / d ^ 2) : ℝ)|
              ≤ 1 * ((n / d ^ 2 : ℕ) : ℝ) :=
                mul_le_mul (abs_moebius_le_one_real d) (abs_epsteinDivisorSum_le habs hq1)
                  (abs_nonneg _) zero_le_one
            _ ≤ (n : ℝ) := by
                rw [one_mul]
                exact_mod_cast Nat.div_le_self n (d ^ 2)
        · rw [abs_zero]; exact Nat.cast_nonneg n
    _ = (n.divisors.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
        exact_mod_cast (by
          have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn,
              Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩
          simpa using Finset.card_le_card hsub)
    _ = (n : ℝ) ^ 2 := by ring

private lemma summable_exp_neg_succ (α : ℝ) (hα : 0 < α) :
    Summable (fun n : ℕ => Real.exp (-α * ((n + 1 : ℕ) : ℝ))) := by
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-α))
  refine h0.congr fun n => ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-- **Exact Untruncated Global `M_D^{PX}(v)` Series Identity (`GRH44.1`):**
    For EVERY `D ≥ 2`, multiplicative quadratic sign `χZ`, and `v > 0` (zero finite cutoff `S`):
    `M_D^{PX}(v) = 2 h ((ζ(2))⁻¹).re √v - (w_D D^{1/4} / √2) ∑_{n ≥ 1} (r_D^{PX}(n) / √n) erfc(√(2π n / (v √D)))`. -/
theorem completePrimeExMD_eq_exact_series {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) (h wD : ℝ)
    {v : ℝ} (hv : 0 < v) :
    let tailPX := ∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
    Summable (fun n : ℕ => ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ∧
    completePrimeExMD D h wD χZ v =
      2 * h * ((riemannZeta 2)⁻¹).re * Real.sqrt v -
        (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * tailPX := by
  intro tailPX
  have _ := h1
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  set cv : ℝ := 2 * Real.pi / (v * Real.sqrt (D : ℝ))
  have hcv_pos : 0 < cv := by dsimp only [cv]; positivity
  let C₀ : ℝ := (2 / Real.sqrt Real.pi) * Real.exp 1
  have hC₀_nn : 0 ≤ C₀ := by positivity
  -- Linear-exponential upper bound trick (`x ≤ exp x` ⇒ `x^2 ≤ exp (2x)`): avoids `summable_pow_mul_geometric`
  have hlin_exp : ∀ (δ t : ℝ), 0 < δ → 0 ≤ t → t ≤ (1 / δ) * Real.exp (δ * t) := fun δ t hδ _ => by
    have h0 := Real.add_one_le_exp (δ * t)
    have h1' : δ * t ≤ Real.exp (δ * t) := by linarith
    calc t = (1 / δ) * (δ * t) := by field_simp [hδ.ne']
      _ ≤ (1 / δ) * Real.exp (δ * t) := mul_le_mul_of_nonneg_left h1' (by positivity)
  -- 1. Summability of the final 1D series `tailPX`
  have htailPX_sum : Summable (fun n : ℕ =>
      ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) := by
    have hdom : Summable (fun n : ℕ => C₀ * (16 / cv ^ 2) * Real.exp (-(cv / 2) * ((n + 1 : ℕ) : ℝ))) :=
      (summable_exp_neg_succ (cv / 2) (by positivity)).mul_left _
    refine Summable.of_norm_bounded hdom fun n => ?_
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hsr1 : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; exact hn1
    have her := erfcR_le_const_mul_exp_neg_sq
      (Real.sqrt_nonneg (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
    rw [Real.sq_sqrt (by positivity)] at her
    have hcv_eq : -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) = -cv * ((n + 1 : ℕ) : ℝ) := by
      dsimp only [cv]; ring
    rw [hcv_eq] at her
    have hl := hlin_exp (cv / 4) ((n + 1 : ℕ) : ℝ) (by positivity) (by positivity)
    have hsq_exp : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (16 / cv ^ 2) * Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ)) := by
      calc ((n + 1 : ℕ) : ℝ) ^ 2
          ≤ ((1 / (cv / 4)) * Real.exp ((cv / 4) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hl 2
        _ = (16 / cv ^ 2) * (Real.exp ((cv / 4) * ((n + 1 : ℕ) : ℝ)) * Real.exp ((cv / 4) * ((n + 1 : ℕ) : ℝ))) := by
            ring
        _ = (16 / cv ^ 2) * Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      abs_of_nonneg (erfcR_nonneg _)]
    have hfrac : |(completePrimeExEpsteinSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (le_trans (abs_completePrimeExEpsteinSum_le habs (Nat.succ_pos n))
        (le_mul_of_one_le_right (by positivity) hsr1))
    have hexp_n : Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ)) * Real.exp (-cv * ((n + 1 : ℕ) : ℝ)) =
        Real.exp (-(cv / 2) * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (|(completePrimeExEpsteinSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
        ≤ ((16 / cv ^ 2) * Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ))) *
            (C₀ * Real.exp (-cv * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul (le_trans hfrac hsq_exp) her (erfcR_nonneg _) (by positivity)
      _ = C₀ * (16 / cv ^ 2) * (Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ)) * Real.exp (-cv * ((n + 1 : ℕ) : ℝ))) := by
          dsimp only [C₀]; ring
      _ = C₀ * (16 / cv ^ 2) * Real.exp (-(cv / 2) * ((n + 1 : ℕ) : ℝ)) := by
          rw [hexp_n]
  -- 2. Define 2D integrand `g : ℕ × ℕ → ℝ` and prove `‖g p‖` summable over `ℕ × ℕ`
  let g : ℕ × ℕ → ℝ := fun p =>
    ((ArithmeticFunction.moebius (p.1 + 1) : ℝ) * (epsteinDivisorSum χZ (p.2 + 1) : ℝ) /
      (((p.1 + 1 : ℕ) : ℝ) * Real.sqrt ((p.2 + 1 : ℕ) : ℝ))) *
      erfcR (Real.sqrt (cv * ((((p.1 + 1 : ℕ) : ℝ) ^ 2) * ((p.2 + 1 : ℕ) : ℝ))))
  let f₁ : ℕ → ℝ := fun d => Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ))
  let f₂ : ℕ → ℝ := fun m => C₀ * (4 / cv) * Real.exp (-(cv / 4) * ((m + 1 : ℕ) : ℝ))
  have hf₁_sum : Summable f₁ := summable_exp_neg_succ (cv / 2) (by positivity)
  have hf₂_sum : Summable f₂ := (summable_exp_neg_succ (cv / 4) (by positivity)).mul_left _
  have hprod_sum : Summable (fun p : ℕ × ℕ => f₁ p.1 * f₂ p.2) :=
    hf₁_sum.mul_of_nonneg hf₂_sum (fun d => (Real.exp_pos _).le) (fun m => by dsimp only [f₂]; positivity)
  have hg_norm_sum : Summable (fun p : ℕ × ℕ => ‖g p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨d, m⟩ => ?_) hprod_sum
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have her_bd := erfcR_le_const_mul_exp_neg_sq
      (Real.sqrt_nonneg (cv * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ))))
    rw [Real.sq_sqrt (by positivity)] at her_bd
    have hexp_split : (cv / 2) * ((d + 1 : ℕ) : ℝ) + (cv / 2) * ((m + 1 : ℕ) : ℝ) ≤
        cv * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ)) := by
      have ha1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
      have ha_ge : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hab : ((d + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ≤ 2 * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ)) := by
        nlinarith
      nlinarith
    have hexp_le : Real.exp (-(cv * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ)))) ≤
        Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) * Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hl_m := hlin_exp (cv / 4) ((m + 1 : ℕ) : ℝ) (by positivity) (by positivity)
    have hm_exp : ((m + 1 : ℕ) : ℝ) ≤ (4 / cv) * Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ)) := by
      simpa [one_div_div] using hl_m
    dsimp only [g, f₁, f₂]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_of_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))),
      abs_of_nonneg (erfcR_nonneg _)]
    have hnum_le : |(ArithmeticFunction.moebius (d + 1) : ℝ)| * |(epsteinDivisorSum χZ (m + 1) : ℝ)| ≤
        ((m + 1 : ℕ) : ℝ) := by
      calc |(ArithmeticFunction.moebius (d + 1) : ℝ)| * |(epsteinDivisorSum χZ (m + 1) : ℝ)|
          ≤ 1 * ((m + 1 : ℕ) : ℝ) :=
            mul_le_mul (abs_moebius_le_one_real (d + 1)) (abs_epsteinDivisorSum_le habs (Nat.succ_pos m))
              (abs_nonneg _) zero_le_one
        _ = ((m + 1 : ℕ) : ℝ) := one_mul _
    have hden_ge : 1 ≤ ((d + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
      have hsr_m : 1 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; exact hm1
      nlinarith
    have hfrac_le : |(ArithmeticFunction.moebius (d + 1) : ℝ)| * |(epsteinDivisorSum χZ (m + 1) : ℝ)| /
        (((d + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (le_trans hnum_le (le_mul_of_one_le_right (by positivity) hden_ge))
    calc (|(ArithmeticFunction.moebius (d + 1) : ℝ)| * |(epsteinDivisorSum χZ (m + 1) : ℝ)| /
          (((d + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ))) *
          erfcR (Real.sqrt (cv * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ))))
        ≤ ((4 / cv) * Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ))) *
            (C₀ * (Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) * Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ)))) :=
          mul_le_mul (le_trans hfrac_le hm_exp)
            (le_trans her_bd (mul_le_mul_of_nonneg_left hexp_le hC₀_nn)) (erfcR_nonneg _) (by positivity)
      _ = Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) *
            (C₀ * (4 / cv) * Real.exp (-(cv / 4) * ((m + 1 : ℕ) : ℝ))) := by
          have hexp_m : Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ)) * Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ)) =
              Real.exp (-(cv / 4) * ((m + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (4 / cv) * Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ)) *
                (C₀ * (Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) * Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ))))
              = Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) *
                  (C₀ * (4 / cv) * (Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ)) *
                    Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ)))) := by ring
            _ = Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) *
                  (C₀ * (4 / cv) * Real.exp (-(cv / 4) * ((m + 1 : ℕ) : ℝ))) := by rw [hexp_m]
  have hg_sum : Summable g := hg_norm_sum.of_norm
  -- 3. Reindex `∑' p, g p` via `d^2 * (m + 1) = n + 1` onto `tailPX`
  let φ : (Σ n : ℕ, { d : ℕ // d ∈ (n + 1).divisors.filter (fun d => d ^ 2 ∣ n + 1) }) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, ⟨d, _⟩⟩ => (d - 1, (n + 1) / d ^ 2 - 1)
      invFun := fun ⟨d, m⟩ =>
        ⟨(d + 1) ^ 2 * (m + 1) - 1, ⟨d + 1, by
          have hp : 1 ≤ (d + 1) ^ 2 * (m + 1) := Nat.mul_pos (pow_pos (Nat.succ_pos d) 2) (Nat.succ_pos m)
          have hsub_eq : (d + 1) ^ 2 * (m + 1) - 1 + 1 = (d + 1) ^ 2 * (m + 1) := Nat.sub_add_cancel hp
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by rw [hsub_eq]; exact Nat.ne_of_gt hp⟩, ?_⟩
          · rw [hsub_eq]
            exact dvd_trans (dvd_pow_self (d + 1) (by norm_num : 2 ≠ 0)) (dvd_mul_right _ _)
          · rw [hsub_eq]; exact dvd_mul_right _ _⟩⟩
      left_inv := fun ⟨n, ⟨d, hd⟩⟩ => by
        have hd2 : d ^ 2 ∣ n + 1 := (Finset.mem_filter.mp hd).2
        have hd_pos : 1 ≤ d := by
          rcases Nat.eq_zero_or_pos d with rfl | hdp
          · simp at hd2
          · exact hdp
        have hq_pos : 0 < (n + 1) / d ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd2) (pow_pos hd_pos 2)
        have hmul : d ^ 2 * ((n + 1) / d ^ 2) = n + 1 := Nat.mul_div_cancel' hd2
        have hn_eq : (d - 1 + 1) ^ 2 * ((n + 1) / d ^ 2 - 1 + 1) - 1 = n := by
          rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, hmul, Nat.add_sub_cancel]
        refine Sigma.ext hn_eq ?_
        apply (Subtype.heq_iff_coe_eq (fun x => by dsimp only; simp only [hn_eq])).mpr
        exact Nat.sub_add_cancel hd_pos
      right_inv := fun ⟨d, m⟩ => by
        have hp : 1 ≤ (d + 1) ^ 2 * (m + 1) := Nat.mul_pos (pow_pos (Nat.succ_pos d) 2) (Nat.succ_pos m)
        ext
        · dsimp only; exact Nat.add_sub_cancel d 1
        · dsimp only
          rw [Nat.sub_add_cancel hp, Nat.mul_div_cancel_left _ (pow_pos (Nat.succ_pos d) 2), Nat.add_sub_cancel] }
  have hσ_sum : Summable (fun s => g (φ s)) := hg_sum.comp_injective φ.injective
  have h2d_eq_tail : (∑' p : ℕ × ℕ, g p) = tailPX := by
    rw [(φ.tsum_eq g).symm, hσ_sum.tsum_sigma' fun _ => Summable.of_finite]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    let fn : ℕ → ℝ := fun d =>
      ((ArithmeticFunction.moebius d : ℝ) * (epsteinDivisorSum χZ ((n + 1) / d ^ 2) : ℝ) /
        Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
    have hcon : (∑ d ∈ ((n + 1).divisors.filter (fun d => d ^ 2 ∣ n + 1)).attach, g (φ ⟨n, d⟩)) =
        ∑ d ∈ ((n + 1).divisors.filter (fun d => d ^ 2 ∣ n + 1)).attach, fn d.1 := by
      refine Finset.sum_congr rfl fun ⟨d, hd⟩ _ => ?_
      have hd2 : d ^ 2 ∣ n + 1 := (Finset.mem_filter.mp hd).2
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hdp
        · simp at hd2
        · exact hdp
      have hq_pos : 1 ≤ (n + 1) / d ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd2) (pow_pos hd_pos 2)
      have hmul : d ^ 2 * ((n + 1) / d ^ 2) = n + 1 := Nat.mul_div_cancel' hd2
      have hsq_cast : ((d : ℝ) * Real.sqrt (((n + 1) / d ^ 2 : ℕ) : ℝ)) = Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg d), ← Real.sqrt_mul (sq_nonneg _)]
        congr 1; exact_mod_cast hmul
      have harg_eq : cv * (((d : ℝ) ^ 2) * (((n + 1) / d ^ 2 : ℕ) : ℝ)) =
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)) := by
        have hc_mul : (((d : ℝ) ^ 2) * (((n + 1) / d ^ 2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast hmul
        dsimp only [cv]; rw [hc_mul]; ring
      have hphi : φ ⟨n, ⟨d, hd⟩⟩ = (d - 1, (n + 1) / d ^ 2 - 1) := rfl
      rw [hphi]
      dsimp only [g, fn]
      rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, hsq_cast, harg_eq]
    rw [hcon, Finset.sum_attach ((n + 1).divisors.filter (fun d => d ^ 2 ∣ n + 1)) fn]
    dsimp only [fn]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    congr 2
    unfold completePrimeExEpsteinSum
    push_cast
    rw [Finset.sum_filter]
  -- 4. Split `completePrimeExMD` into leading `6/π^2` sum minus `(wD * D^{1/4}/√2) * ∑' d, ∑' m, g(d, m)`
  have hlead_sum : Summable (fun d : ℕ =>
      (2 * h * Real.sqrt v) * ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2)) := by
    have hR : Summable (fun d : ℕ =>
        (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) := by
      refine Summable.of_norm_bounded summable_one_div_succ_sq fun d => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (((d + 1 : ℕ) : ℝ)))]
      exact div_le_div_of_nonneg_right (abs_moebius_le_one_real (d + 1)) (sq_nonneg _)
    exact hR.mul_left _
  have htail_d_sum : Summable (fun d : ℕ =>
      (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * ∑' m : ℕ, g (d, m)) := by
    have hrow_norm_sum : ∀ d : ℕ, Summable (fun m : ℕ => ‖g (d, m)‖) := fun d =>
      hg_norm_sum.comp_injective fun m₁ m₂ heq => by cases heq; rfl
    have hcol : Summable (fun d : ℕ => ∑' m : ℕ, g (d, m)) := by
      refine Summable.of_norm_bounded (hf₁_sum.mul_left (∑' m : ℕ, f₂ m)) fun d => ?_
      have hts_le : ‖∑' m : ℕ, g (d, m)‖ ≤ ∑' m : ℕ, ‖g (d, m)‖ := norm_tsum_le_tsum_norm (hrow_norm_sum d)
      have hpt : ∀ m : ℕ, ‖g (d, m)‖ ≤ f₁ d * f₂ m := fun m => by
        have := (summable_iff_vanishing_norm.mp hg_norm_sum)
        -- Reuse direct pointwise bound via `hm1`
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
        have her_bd := erfcR_le_const_mul_exp_neg_sq
          (Real.sqrt_nonneg (cv * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ))))
        rw [Real.sq_sqrt (by positivity)] at her_bd
        have hexp_split : (cv / 2) * ((d + 1 : ℕ) : ℝ) + (cv / 2) * ((m + 1 : ℕ) : ℝ) ≤
            cv * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ)) := by
          have ha1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
          have ha_ge : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hab : ((d + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ≤ 2 * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ)) := by
            nlinarith
          nlinarith
        have hexp_le : Real.exp (-(cv * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ)))) ≤
            Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) * Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hl_m := hlin_exp (cv / 4) ((m + 1 : ℕ) : ℝ) (by positivity) (by positivity)
        have hm_exp : ((m + 1 : ℕ) : ℝ) ≤ (4 / cv) * Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ)) := by
          simpa [one_div_div] using hl_m
        dsimp only [g, f₁, f₂]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
          abs_of_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))),
          abs_of_nonneg (erfcR_nonneg _)]
        have hnum_le : |(ArithmeticFunction.moebius (d + 1) : ℝ)| * |(epsteinDivisorSum χZ (m + 1) : ℝ)| ≤
            ((m + 1 : ℕ) : ℝ) := by
          calc |(ArithmeticFunction.moebius (d + 1) : ℝ)| * |(epsteinDivisorSum χZ (m + 1) : ℝ)|
              ≤ 1 * ((m + 1 : ℕ) : ℝ) :=
                mul_le_mul (abs_moebius_le_one_real (d + 1)) (abs_epsteinDivisorSum_le habs (Nat.succ_pos m))
                  (abs_nonneg _) zero_le_one
            _ = ((m + 1 : ℕ) : ℝ) := one_mul _
        have hden_ge : 1 ≤ ((d + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
          have hsr_m : 1 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; exact hm1
          nlinarith
        have hfrac_le : |(ArithmeticFunction.moebius (d + 1) : ℝ)| * |(epsteinDivisorSum χZ (m + 1) : ℝ)| /
            (((d + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) :=
          (div_le_iff₀ (by positivity)).mpr (le_trans hnum_le (le_mul_of_one_le_right (by positivity) hden_ge))
        calc (|(ArithmeticFunction.moebius (d + 1) : ℝ)| * |(epsteinDivisorSum χZ (m + 1) : ℝ)| /
              (((d + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ))) *
              erfcR (Real.sqrt (cv * (((d + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ))))
            ≤ ((4 / cv) * Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ))) *
                (C₀ * (Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) * Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ)))) :=
              mul_le_mul (le_trans hfrac_le hm_exp)
                (le_trans her_bd (mul_le_mul_of_nonneg_left hexp_le hC₀_nn)) (erfcR_nonneg _) (by positivity)
          _ = Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) *
                (C₀ * (4 / cv) * Real.exp (-(cv / 4) * ((m + 1 : ℕ) : ℝ))) := by
              have hexp_m : Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ)) * Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ)) =
                  Real.exp (-(cv / 4) * ((m + 1 : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (4 / cv) * Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ)) *
                    (C₀ * (Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) * Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ))))
                  = Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) *
                      (C₀ * (4 / cv) * (Real.exp ((cv / 4) * ((m + 1 : ℕ) : ℝ)) *
                        Real.exp (-(cv / 2) * ((m + 1 : ℕ) : ℝ)))) := by ring
                _ = Real.exp (-(cv / 2) * ((d + 1 : ℕ) : ℝ)) *
                      (C₀ * (4 / cv) * Real.exp (-(cv / 4) * ((m + 1 : ℕ) : ℝ))) := by rw [hexp_m]
      have hts_bd : ∑' m : ℕ, ‖g (d, m)‖ ≤ ∑' m : ℕ, f₁ d * f₂ m :=
        (hrow_norm_sum d).tsum_le_tsum hpt (hf₂_sum.mul_left _)
      rw [tsum_mul_left] at hts_bd
      calc ‖∑' m : ℕ, g (d, m)‖ ≤ f₁ d * ∑' m : ℕ, f₂ m := le_trans hts_le hts_bd
        _ = (∑' m : ℕ, f₂ m) * f₁ d := mul_comm _ _
    exact hcol.mul_left _
  have hsplit_eq : ∀ d : ℕ,
      (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
          exactFlickerMD D h wD χZ (v / ((d + 1 : ℕ) : ℝ) ^ 2) =
        (2 * h * Real.sqrt v) * ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * ∑' m : ℕ, g (d, m) := fun d => by
    unfold exactFlickerMD
    have hd_pos : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    have hsqrt_div : Real.sqrt (v / ((d + 1 : ℕ) : ℝ) ^ 2) = Real.sqrt v / ((d + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_div hv.le, Real.sqrt_sq hd_pos.le]
    have hpull : (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((v / ((d + 1 : ℕ) : ℝ) ^ 2) * Real.sqrt (D : ℝ)))) =
        ∑' m : ℕ, g (d, m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have harg : 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ((v / ((d + 1 : ℕ) : ℝ) ^ 2) * Real.sqrt (D : ℝ)) =
          cv * ((((d + 1 : ℕ) : ℝ) ^ 2) * ((m + 1 : ℕ) : ℝ)) := by
        dsimp only [cv]; field_simp [hd_pos.ne', hv.ne', hsrD.ne']
      dsimp only [g]
      rw [harg]; ring
    have hreord1 : (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        (2 * h * Real.sqrt (v / ((d + 1 : ℕ) : ℝ) ^ 2)) =
        (2 * h * Real.sqrt v) * ((ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) := by
      rw [hsqrt_div]; ring
    have hreord2 : (ArithmeticFunction.moebius (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) *
        ((wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          ∑' n : ℕ, ((epsteinDivisorSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((v / ((d + 1 : ℕ) : ℝ) ^ 2) * Real.sqrt (D : ℝ))))) =
        (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * ∑' m : ℕ, g (d, m) := by
      rw [← hpull]; ring
    rw [mul_sub, hreord1, hreord2]
  refine ⟨htailPX_sum, ?_⟩
  unfold completePrimeExMD
  rw [tsum_congr hsplit_eq, hlead_sum.tsum_sub htail_d_sum, tsum_mul_left, tsum_mul_left,
    tsum_moebius_div_sq_eq_inv_zetaTwo.1, ← hg_sum.tsum_prod, h2d_eq_tail]
  ring

-- ============================================================================
-- SECTION 3: SPLIT-DESERT COLLAPSE & HONEST TIER-(B) `n = 1` SCOPE (`RH-GUARD-27`)
-- ============================================================================

/-- **Exact Split-Desert Collapse (`GRH44.2`):**
    Whenever every prime `p < P_split` is inert (`χZ p = -1`), every `2 ≤ n < P_split` vanishes
    (`r_D^{PX}(n) = 0`), collapsing the entire pre-split tail strictly to the single `n = 1` term
    plus split/ramified modes `n ≥ P_split` (`P_split ≥ 2`). -/
theorem completePrimeExMD_split_desert_collapse {D P_split : ℕ} (hD2 : 2 ≤ D) (hP2 : 2 ≤ P_split)
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    (hdesert : ∀ p : ℕ, Nat.Prime p → p < P_split → χZ (p : ℤ) = -1)
    (h wD : ℝ) {v : ℝ} (hv : 0 < v) :
    let tailHigh := ∑' k : ℕ, ((completePrimeExEpsteinSum χZ (P_split + k) : ℝ) /
        Real.sqrt ((P_split + k : ℕ) : ℝ)) *
      erfcR (Real.sqrt (2 * Real.pi * ((P_split + k : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
    completePrimeExMD D h wD χZ v =
      2 * h * ((riemannZeta 2)⁻¹).re * Real.sqrt v -
        (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          (erfcR (Real.sqrt (2 * Real.pi / (v * Real.sqrt (D : ℝ)))) + tailHigh) := by
  intro tailHigh
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hex := completePrimeExMD_eq_exact_series hD2 hχ.map_one habs h wD hv
  have hvanish := (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).2.2.2 P_split hdesert
  set f : ℕ → ℝ := fun n =>
    ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
  have hf_sum : Summable f := hex.1
  have hsplit := (hf_sum.sum_add_tsum_nat_add (P_split - 1)).symm
  have hprefix_eq : (∑ n ∈ Finset.range (P_split - 1), f n) =
      erfcR (Real.sqrt (2 * Real.pi / (v * Real.sqrt (D : ℝ)))) := by
    have h0mem : 0 ∈ Finset.range (P_split - 1) := Finset.mem_range.mpr (by lia)
    rw [← Finset.add_sum_erase (Finset.range (P_split - 1)) f h0mem]
    have hf0 : f 0 = erfcR (Real.sqrt (2 * Real.pi / (v * Real.sqrt (D : ℝ)))) := by
      dsimp only [f]
      rw [zero_add, completePrimeExEpsteinSum_one hχ]
      simp
    have herase0 : (∑ n ∈ (Finset.range (P_split - 1)).erase 0, f n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      obtain ⟨hne0, hnlt⟩ := Finset.mem_erase.mp hn
      have hn1_gt : 1 < n + 1 := by lia
      have hn1_lt : n + 1 < P_split := by have := Finset.mem_range.mp hnlt; lia
      have hr0 := hvanish (n + 1) hn1_gt hn1_lt
      dsimp only [f]; rw [hr0]; simp
    rw [hf0, herase0, add_zero]
  have htail_eq : (∑' k : ℕ, f (k + (P_split - 1))) = tailHigh := by
    refine tsum_congr fun k => ?_
    have hk_idx : k + (P_split - 1) + 1 = P_split + k := by lia
    dsimp only [f, tailHigh]
    rw [hk_idx]
  rw [hex.2, hsplit, hprefix_eq, htail_eq]

private lemma quadMultCharZ_of_lift {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) :
    QuadMultCharZ χZ := by
  have hprops := isRealCharLift_props hD2 hlift
  refine ⟨hprops.2.1, fun a b => ?_, fun p _ => ?_⟩
  · have ha := hlift.1 (a : ℤ)
    have hb := hlift.1 (b : ℤ)
    have hab' := hlift.1 ((a * b : ℕ) : ℤ)
    have hmulZ : (((a * b : ℕ) : ℤ) : ZMod D) = ((a : ℤ) : ZMod D) * ((b : ℤ) : ZMod D) := by
      push_cast; ring
    have hC : ((χZ ((a * b : ℕ) : ℤ) : ℤ) : ℂ) = ((χZ (a : ℤ) * χZ (b : ℤ) : ℤ) : ℂ) := by
      rw [hab', hmulZ, map_mul, ← ha, ← hb]
      push_cast; rfl
    exact Int.cast_injective hC
  · have hab : |(χZ (p : ℤ) : ℝ)| ≤ 1 := hprops.2.2.1 (p : ℤ)
    have hZ : -1 ≤ χZ (p : ℤ) ∧ χZ (p : ℤ) ≤ 1 := by
      rw [abs_le] at hab
      exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
    lia

/-- **Tier-(A) Untruncated Siegel Weld & Tier-(B) `n = 1` Scope Boundary (`RH-GUARD-27`):**
    1. **Tier (A):** Combines `completePrimeExMD_eq_exact_series`, `completePrimeEx_LSeries_eq_zeta_div_zetaTwo_mul_LFunction`,
       `inv_zeta_two_mul_re_pos_and_siegel_weld`, and `GRH42.1`'s unconditional `EpsteinThetaZeroSlackContract`
       for all odd real primitive characters (`0 < ((ζ(2σ))⁻¹).re` ∀ `σ > 1/2`, zero cutoff `S`).
    2. **Tier (B) (`RH-GUARD-27`):** On `64 * π² < D` (`λ = 4`, `v₀ = 8π / √D ∈ (0, 1)`), removing ALL
       inert squares shrinks the leading `√v` slope by `6 / π² ≈ 0.6079` while keeping `r_D^{PX}(1) = 1`;
       thus `L₁ < (π² / 6)(√π / 4) erfc(1/2) ≈ 0.34950` forces `completePrimeExMD D h wD χZ v₀ < 0` from
       `n = 1` alone (showing why single-integrated `M_D^{PX}` still pairs naturally with `M_D^{(2)}`). -/
theorem completePrimeExMD_siegel_weld_and_n1_scope {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD) :
    (∀ σ : ℝ, (1 / 2 : ℝ) < σ →
      0 < ((riemannZeta (2 * (σ : ℂ)))⁻¹).re ∧
      (∀ s : ℂ, 1 < s.re →
        LSeries (fun n => (completePrimeExEpsteinSum χZ n : ℂ)) s =
          (riemannZeta s / riemannZeta (2 * s)) * DirichletCharacter.LFunction χ s)) ∧
    (∀ v : ℝ, 0 < v →
      completePrimeExMD D (epsteinClassNumberH D wD χZ) wD χZ v =
        2 * epsteinClassNumberH D wD χZ * ((riemannZeta 2)⁻¹).re * Real.sqrt v -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
            ∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
              erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ∧
    (1 < (riemannZeta 2).re ∧ (64 * Real.pi ^ 2 < (D : ℝ) →
      ∀ L1 : ℝ, L1 < (riemannZeta 2).re * (Real.sqrt Real.pi / 4) * erfcR (1 / 2) →
      let v0 : ℝ := 4 * (2 * Real.pi / Real.sqrt (D : ℝ))
      let h : ℝ := wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi)
      0 < v0 ∧ v0 < 1 ∧ completePrimeExMD D h wD χZ v0 < 0)) := by
  have hprops := isRealCharLift_props hD2 hlift
  have hqm : QuadMultCharZ χZ := quadMultCharZ_of_lift hD2 hlift
  have hweld := inv_zeta_two_mul_re_pos_and_siegel_weld hD2 hprim hodd hinv hroot hlift
  have hz2 := tsum_moebius_div_sq_eq_inv_zetaTwo
  refine ⟨fun σ hσ => ⟨(hweld.1 σ hσ).2.2.2, fun s hs => (completePrimeEx_LSeries_eq_zeta_div_zetaTwo_mul_LFunction hD2 hlift hs).2⟩,
    fun v hv => (completePrimeExMD_eq_exact_series hD2 hprops.2.1 hprops.2.2.1 (epsteinClassNumberH D wD χZ) wD hv).2,
    hz2.2.1, fun hD_gt L1 hL1_small => ?_⟩
  intro v0 h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_trans (by positivity) hD_gt
  have hsqD_gt : 8 * Real.pi < Real.sqrt (D : ℝ) := by rw [Real.lt_sqrt (by positivity)]; linarith
  have hv0_pos : 0 < v0 := by dsimp only [v0]; positivity
  have hv0_lt1 : v0 < 1 := by
    dsimp only [v0]
    rw [show 4 * (2 * Real.pi / Real.sqrt (D : ℝ)) = 8 * Real.pi / Real.sqrt (D : ℝ) by ring,
      div_lt_one (Real.sqrt_pos.mpr hD_pos)]
    exact hsqD_gt
  refine ⟨hv0_pos, hv0_lt1, ?_⟩
  have hex := completePrimeExMD_eq_exact_series hD2 hprops.2.1 hprops.2.2.1 h wD hv0_pos
  rw [hex.2]
  have hD_nat_pos : 0 < D := by lia
  have halg := scaleInvariant_MD_algebra (L1 := L1) hD_nat_pos hwD (by norm_num : (0 : ℝ) < 4)
  dsimp only at halg
  have hpref_pos : 0 < wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by positivity
  have hterm_nn : ∀ n : ℕ, 0 ≤ ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v0 * Real.sqrt (D : ℝ)))) := fun n =>
    mul_nonneg (div_nonneg (by exact_mod_cast (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hqm).1 (n + 1) (Nat.succ_pos n))
      (Real.sqrt_nonneg _)) (erfcR_nonneg _)
  have hn1_le : erfcR (1 / 2) ≤
      ∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v0 * Real.sqrt (D : ℝ)))) := by
    have h0le := Summable.le_tsum hex.1 0 (fun n _ => hterm_nn n)
    have h0eq : ((completePrimeExEpsteinSum χZ (0 + 1) : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ)) *
        erfcR (Real.sqrt (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / (v0 * Real.sqrt (D : ℝ)))) = erfcR (1 / 2) := by
      have ha0 : 2 * Real.pi * 1 / (v0 * Real.sqrt (D : ℝ)) = 1 / 4 := by
        have h2 := halg.2 0
        rw [show 4 * (2 * Real.pi / Real.sqrt (D : ℝ)) = v0 from rfl] at h2
        simpa using h2
      rw [zero_add, completePrimeExEpsteinSum_one hqm, Int.cast_one, Nat.cast_one, Real.sqrt_one, div_one, one_mul,
        ha0]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [h0le, h0eq]
  have hlead_eq : 2 * h * ((riemannZeta 2)⁻¹).re * Real.sqrt v0 =
      (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
        (((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 * Real.sqrt 4) := by
    have hs1 := halg.1
    rw [show 4 * (2 * Real.pi / Real.sqrt (D : ℝ)) = v0 from rfl] at hs1
    calc 2 * h * ((riemannZeta 2)⁻¹).re * Real.sqrt v0
        = ((riemannZeta 2)⁻¹).re * (2 * h * Real.sqrt v0) := by ring
      _ = ((riemannZeta 2)⁻¹).re * (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 *
            (2 / Real.sqrt Real.pi * L1 * Real.sqrt 4)) := by rw [hs1]
      _ = (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
            (((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 * Real.sqrt 4) := by ring
  have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hinv_pos : 0 < ((riemannZeta 2)⁻¹).re := hz2.2.2.1
  have hinv_mul : ((riemannZeta 2)⁻¹).re * (riemannZeta 2).re = 1 := hz2.2.2.2
  have hbr_lt : ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 * Real.sqrt 4 < erfcR (1 / 2) := by
    rw [hsq4]
    calc ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 * 2
        = (((riemannZeta 2)⁻¹).re * (4 / Real.sqrt Real.pi)) * L1 := by ring
      _ < (((riemannZeta 2)⁻¹).re * (4 / Real.sqrt Real.pi)) *
            ((riemannZeta 2).re * (Real.sqrt Real.pi / 4) * erfcR (1 / 2)) :=
          mul_lt_mul_of_pos_left hL1_small (by positivity)
      _ = (((riemannZeta 2)⁻¹).re * (riemannZeta 2).re) *
            ((4 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 4)) * erfcR (1 / 2) := by ring
      _ = erfcR (1 / 2) := by
          rw [hinv_mul, one_mul]
          have h4 : (4 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 4) = 1 := by
            field_simp [hsqpi.ne']
          rw [h4, one_mul]
  rw [hlead_eq]
  have hlt := mul_lt_mul_of_pos_left (lt_of_lt_of_le hbr_lt hn1_le) hpref_pos
  linarith [hlt]

end

#print axioms completePrimeExMD_summable
#print axioms tsum_moebius_div_sq_eq_inv_zetaTwo
#print axioms completePrimeExMD_eq_exact_series
#print axioms completePrimeExMD_split_desert_collapse
#print axioms completePrimeExMD_siegel_weld_and_n1_scope

end ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
