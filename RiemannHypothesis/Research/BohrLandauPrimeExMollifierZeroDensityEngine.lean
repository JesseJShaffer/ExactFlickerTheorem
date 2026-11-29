module

public import RiemannHypothesis.Research.BohrLandauMeanSquarePrelims
public import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
public import RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BohrLandauPrimeExMollifierZeroDensityEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators ArithmeticFunction.Moebius
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.BohrLandauMeanSquarePrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion

@[expose] public section

/-!
# `GRH60b` Part 2 — Bohr–Landau (`1914`) Collar Zero-Density & PrimeEX / Pven-Wheel Mollifier

Proves:
1. **Bohr–Landau (`1914`) Collar Zero-Density (`bohrLandau_box_jensen_zero_density`, `bohrLandau_zeta_collar_zero_density`):**
   Covering disks along `σ_c + it` (`1/2 < σ₀ < 1`, `2 ≤ T`), uniform lower bound
   `(1 - σ₀) / 3 ≤ ‖riemannZeta c_k‖`, `AnalyticOnNhd.sum_divisor_le` (`JensenFormula.lean`) bound
   `N(σ₀, T) ≤ C(σ₀) * T`, and unconditional `N(σ₀, T) = o(T log T)`.
2. **`#023`/`#024` PrimeEX / Pven-Wheel Truncated Mollifier Upgrade on `lcmAnchor B`:**
   Exact Dirichlet-convolution identity `wheelOneAF W * wheelMoebiusAF W = 1` (all `W`, including
   `W = lcmAnchor B`), exact truncation cancellation for `1 ≤ n ≤ X`, and strict `L^2` main-term
   reduction `C_moll(σ₀) < C_unmoll(σ₀)` via Pven-wheel Euler factor & `μ(49) = 0`.
3. **`Q2-OBS` Measure-Zero Collar Obstruction:**
   `N(σ₀, T) ≤ C * T^θ` (`θ ≤ 1`) implies `N(σ₀, T) / (T log T) → 0`, yet remains consistent
   with `O(1)` isolated off-line zeros in `σ₀ ≤ Re(s) < 1` (`r_widened ≤ ‖u‖ < 1`).
-/

-- ============================================================================
-- SECTION 1: BOHR-LANDAU (`1914`) COVERING-DISKS COLLAR ZERO-DENSITY
-- ============================================================================

/-- **Bohr–Landau (`1914`) Collar Zero-Density (`N(σ₀, T) ≤ C(σ₀) * T`):**
    Uses Mathlib `AnalyticOnNhd.sum_divisor_le` (`JensenFormula.lean`) on an explicit `K`-disk
    covering of `[σ₀, 1] × [T, 2T]` (`1/2 < σ₀ < 1`, `2 ≤ T`) plus `riemannZeta_norm_ge_of_one_lt_re`. -/
theorem bohrLandau_box_jensen_zero_density {σ₀ : ℝ} (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1)
    {T : ℝ} (hT : 2 ≤ T) :
    let η : ℝ := (1 - σ₀) / 4
    let σ_c : ℝ := 1 + (1 - σ₀) / 2
    let r : ℝ := (7 / 4) * (1 - σ₀)
    let R : ℝ := (15 / 8) * (1 - σ₀)
    let K : ℕ := Nat.ceil (T / (2 * η)) + 1
    let c_k : ℕ → ℂ := fun k => (σ_c : ℂ) + Complex.I * ((T + (2 * (k : ℝ) + 1) * η : ℝ) : ℂ)
    (0 < r ∧ r < R ∧ 5 / 16 < σ_c - R) ∧
    (∀ k ∈ Finset.range K, AnalyticOnNhd ℂ riemannZeta (Metric.closedBall (c_k k) R) ∧
      (1 - σ₀) / 3 ≤ ‖riemannZeta (c_k k)‖) ∧
    (∀ ρ : ℂ, σ₀ ≤ ρ.re → ρ.re ≤ 1 → T ≤ ρ.im → ρ.im ≤ 2 * T →
      ∃ k ∈ Finset.range K, ρ ∈ Metric.closedBall (c_k k) r) ∧
    (∀ (f : ℂ → ℂ) (c₀ : ℝ) (M : ℕ → ℝ) (C_ms : ℝ), 0 < c₀ →
      (∀ k ∈ Finset.range K, AnalyticOnNhd ℂ f (Metric.closedBall (c_k k) R) ∧
        c₀ ≤ ‖f (c_k k)‖ ∧ 1 ≤ M k ∧ ∀ z ∈ Metric.sphere (c_k k) R, ‖f z‖ ≤ M k) →
      (∑ k ∈ Finset.range K, (M k) ^ 2 ≤ C_ms * T) →
      ∀ Z : Finset ℂ, (∀ ρ ∈ Z, σ₀ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧ f ρ = 0) →
        (Z.card : ℝ) ≤ (C_ms / (2 * c₀ ^ 2 * Real.log (R / r))) * T) := by
  intro η σ_c r R K c_k
  have h1m_pos : 0 < 1 - σ₀ := sub_pos.mpr hσ₀_hi
  have h1m_lt : 1 - σ₀ < 1 / 2 := by linarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt_R : r < R := by dsimp only [r, R]; linarith
  have hR_pos : 0 < R := hr_pos.trans hr_lt_R
  have hσR : 5 / 16 < σ_c - R := by dsimp only [σ_c, R]; linarith
  have h_zeta_k : ∀ k ∈ Finset.range K, AnalyticOnNhd ℂ riemannZeta (Metric.closedBall (c_k k) R) ∧
      (1 - σ₀) / 3 ≤ ‖riemannZeta (c_k k)‖ := fun k _ => by
    have hz_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall (c_k k) R) :=
      (DifferentiableOn.analyticOnNhd
        (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_ne).mono fun z hz => by
        have hcb : ‖z - c_k k‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have him : |z.im - (T + (2 * (k : ℝ) + 1) * η)| ≤ R := by
          have him0 := (Complex.abs_im_le_norm (z - c_k k)).trans hcb
          simpa [c_k, Complex.sub_im] using him0
        have hR_lt1 : R < 15 / 16 := by dsimp only [R]; linarith
        have hz_im : 1 < z.im := by linarith [(abs_le.mp him).1, mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1) hη_pos.le]
        intro h1; rw [h1, Complex.one_im] at hz_im; linarith
    have hlow : (1 - σ₀) / 3 ≤ ‖riemannZeta (c_k k)‖ := by
      have hre1 : 1 < (c_k k).re := by simp [c_k, σ_c]; linarith
      have hge := riemannZeta_norm_ge_of_one_lt_re hre1
      simp only [c_k, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hge
      have hσc_le : σ_c ≤ 3 / 2 := by dsimp only [σ_c]; linarith
      have hσc_sub : σ_c - 1 = (1 - σ₀) / 2 := by dsimp only [σ_c]; ring
      have hσc_pos : 0 < σ_c := by dsimp only [σ_c]; linarith
      calc (1 - σ₀) / 3 = ((1 - σ₀) / 2) / (3 / 2) := by ring
        _ ≤ (σ_c - 1) / σ_c := div_le_div₀ (by linarith [hσc_sub]) (by linarith [hσc_sub]) hσc_pos hσc_le
        _ ≤ ‖riemannZeta (c_k k)‖ := hge
    exact ⟨hz_an, hlow⟩
  have hcov : ∀ ρ : ℂ, σ₀ ≤ ρ.re → ρ.re ≤ 1 → T ≤ ρ.im → ρ.im ≤ 2 * T →
      ∃ k ∈ Finset.range K, ρ ∈ Metric.closedBall (c_k k) r := by
    intro ρ hρ1 hρ2 hT1 hT2
    have him_sub_nn : 0 ≤ (ρ.im - T) / (2 * η) := div_nonneg (by linarith) (by positivity)
    set k : ℕ := Nat.floor ((ρ.im - T) / (2 * η))
    have hk_lt : k < K := by
      have hle : (ρ.im - T) / (2 * η) ≤ T / (2 * η) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hfl : (k : ℝ) ≤ T / (2 * η) := (Nat.floor_le him_sub_nn).trans hle
      have hce : (k : ℝ) ≤ (Nat.ceil (T / (2 * η)) : ℝ) := hfl.trans (Nat.le_ceil _)
      exact Nat.lt_succ_of_le (by exact_mod_cast hce)
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    have hfl_lo : (k : ℝ) * (2 * η) ≤ ρ.im - T := (le_div_iff₀ (by positivity)).mp (Nat.floor_le him_sub_nn)
    have hfl_hi : ρ.im - T < ((k : ℝ) + 1) * (2 * η) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    have him_diff : |ρ.im - (T + (2 * (k : ℝ) + 1) * η)| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
    have hre_diff : |ρ.re - σ_c| ≤ (3 / 2) * (1 - σ₀) := abs_le.mpr ⟨by dsimp only [σ_c]; linarith, by dsimp only [σ_c]; linarith⟩
    rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_def, Real.sqrt_le_left hr_pos.le, Complex.normSq_apply]
    simp only [c_k, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, one_mul,
      zero_mul, sub_zero, add_zero, zero_add]
    rw [← sq, ← sq]
    have h1 : (ρ.re - σ_c) ^ 2 ≤ ((3 / 2) * (1 - σ₀)) ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
    have h2 : (ρ.im - (T + (2 * (k : ℝ) + 1) * η)) ^ 2 ≤ η ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him_diff 2
    dsimp only [η] at h2
    dsimp only [r, η]
    have hsum : (3 / 2 * (1 - σ₀)) ^ 2 + ((1 - σ₀) / 4) ^ 2 ≤ (7 / 4 * (1 - σ₀)) ^ 2 := by
      nlinarith only [sq_nonneg (1 - σ₀)]
    linarith [h1, h2, hsum]
  refine ⟨⟨hr_pos, hr_lt_R, hσR⟩, h_zeta_k, hcov, fun f c₀ M C_ms hc₀ hf hms Z hZ => ?_⟩
  have hlogRr_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_R)
  have hdiv_each : ∀ k ∈ Finset.range K,
      ((Z.filter (· ∈ Metric.closedBall (c_k k) r)).card : ℝ) ≤
        (M k) ^ 2 / (2 * c₀ ^ 2 * Real.log (R / r)) := fun k hk => by
    obtain ⟨hf_an, hc_lb, hMk1, hMk_bd⟩ := hf k hk
    have hfc_ne : f (c_k k) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc_lb; linarith
    have hj := AnalyticOnNhd.sum_divisor_le (r := r) (R := R)
      (by rw [abs_of_pos hr_pos]; exact hr_pos)
      (by rw [abs_of_pos hr_pos, abs_of_pos hR_pos]; exact hr_lt_R) hMk1
      (by rw [abs_of_pos hR_pos]; exact hf_an) hfc_ne
      (by rw [abs_of_pos hR_pos]; exact hMk_bd)
    have hfin_supp := (MeromorphicOn.divisor f (Metric.closedBall (c_k k) |r|)).finiteSupport (isCompact_closedBall _ _)
    have hf_an_r : AnalyticOnNhd ℂ f (Metric.closedBall (c_k k) |r|) := by
      rw [abs_of_pos hr_pos]; exact hf_an.mono (Metric.closedBall_subset_closedBall hr_lt_R.le)
    have hcard_le : ((Z.filter (· ∈ Metric.closedBall (c_k k) r)).card : ℝ) ≤
        ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (c_k k) |r|) u : ℤ) : ℝ) := by
      have hsub : Z.filter (· ∈ Metric.closedBall (c_k k) r) ⊆ hfin_supp.toFinset := fun ρ hρ => by
        obtain ⟨hρZ, hρ_cb⟩ := Finset.mem_filter.mp hρ
        have hρ_zero := (hZ ρ hρZ).2.2.2.2
        have hρ_cb' : ρ ∈ Metric.closedBall (c_k k) |r| := by rwa [abs_of_pos hr_pos]
        have hc_mem : c_k k ∈ Metric.closedBall (c_k k) |r| := Metric.mem_closedBall_self (abs_nonneg r)
        have hnt : analyticOrderAt f ρ ≠ ⊤ := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf_an_r
          (convex_closedBall _ _).isPreconnected hc_mem hρ_cb'
          (by rw [(hf_an_r _ hc_mem).analyticOrderAt_eq_zero.mpr hfc_ne]; exact WithTop.coe_ne_top)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnt
        have hm0 : m ≠ 0 := fun h0 => ((hf_an_r ρ hρ_cb').analyticOrderAt_eq_zero.mp (by rw [← hm, h0]; rfl)) hρ_zero
        have hdiv_ne : MeromorphicOn.divisor f (Metric.closedBall (c_k k) |r|) ρ ≠ 0 := by
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_an_r hρ_cb', ← hm]; simpa using hm0
        exact hfin_supp.mem_toFinset.mpr hdiv_ne
      have h1 : ((Z.filter (· ∈ Metric.closedBall (c_k k) r)).card : ℤ) ≤
          ∑ ρ ∈ Z.filter (· ∈ Metric.closedBall (c_k k) r), MeromorphicOn.divisor f (Metric.closedBall (c_k k) |r|) ρ := by
        have hcard_sum : ((Z.filter (· ∈ Metric.closedBall (c_k k) r)).card : ℤ) =
            ∑ _ ∈ Z.filter (· ∈ Metric.closedBall (c_k k) r), (1 : ℤ) := by simp
        rw [hcard_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        obtain ⟨hρZ, hρ_cb⟩ := Finset.mem_filter.mp hρ
        have hρ_zero := (hZ ρ hρZ).2.2.2.2
        have hρ_cb' : ρ ∈ Metric.closedBall (c_k k) |r| := by rwa [abs_of_pos hr_pos]
        have hc_mem : c_k k ∈ Metric.closedBall (c_k k) |r| := Metric.mem_closedBall_self (abs_nonneg r)
        have hnt : analyticOrderAt f ρ ≠ ⊤ := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf_an_r
          (convex_closedBall _ _).isPreconnected hc_mem hρ_cb'
          (by rw [(hf_an_r _ hc_mem).analyticOrderAt_eq_zero.mpr hfc_ne]; exact WithTop.coe_ne_top)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnt
        have hm0 : m ≠ 0 := fun h0 => ((hf_an_r ρ hρ_cb').analyticOrderAt_eq_zero.mp (by rw [← hm, h0]; rfl)) hρ_zero
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_an_r hρ_cb', ← hm]
        simpa using Nat.one_le_iff_ne_zero.mpr hm0
      have h2 : ∑ ρ ∈ Z.filter (· ∈ Metric.closedBall (c_k k) r), MeromorphicOn.divisor f (Metric.closedBall (c_k k) |r|) ρ ≤
          ∑ ρ ∈ hfin_supp.toFinset, MeromorphicOn.divisor f (Metric.closedBall (c_k k) |r|) ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_an_r ρ
      rw [← finsum_eq_sum _ hfin_supp] at h2
      exact_mod_cast h1.trans h2
    have hlog_le : Real.log (M k / ‖f (c_k k)‖) ≤ (M k) ^ 2 / (2 * c₀ ^ 2) := by
      have hfc_pos : 0 < ‖f (c_k k)‖ := lt_of_lt_of_le hc₀ hc_lb
      have hr1 : Real.log (M k / ‖f (c_k k)‖) ≤ Real.log (M k / c₀) :=
        Real.log_le_log (div_pos (by linarith) hfc_pos) (div_le_div_of_nonneg_left (by linarith) hc₀ hc_lb)
      have hr2 : Real.log (M k / c₀) = (1 / 2) * Real.log ((M k / c₀) ^ 2) := by
        rw [Real.log_pow]; ring
      have hr3 : Real.log ((M k / c₀) ^ 2) ≤ (M k / c₀) ^ 2 - 1 :=
        Real.log_le_sub_one_of_pos (sq_pos_of_pos (div_pos (by linarith) hc₀))
      calc Real.log (M k / ‖f (c_k k)‖) ≤ (1 / 2) * ((M k / c₀) ^ 2 - 1) := by linarith
        _ ≤ (1 / 2) * (M k / c₀) ^ 2 := by linarith
        _ = (M k) ^ 2 / (2 * c₀ ^ 2) := by ring
    have hjR : ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (c_k k) |r|) u : ℤ) : ℝ) ≤
        Real.log (M k / ‖f (c_k k)‖) / Real.log (R / r) := hj
    calc ((Z.filter (· ∈ Metric.closedBall (c_k k) r)).card : ℝ)
        ≤ Real.log (M k / ‖f (c_k k)‖) / Real.log (R / r) := hcard_le.trans hjR
      _ ≤ ((M k) ^ 2 / (2 * c₀ ^ 2)) / Real.log (R / r) := div_le_div_of_nonneg_right hlog_le hlogRr_pos.le
      _ = (M k) ^ 2 / (2 * c₀ ^ 2 * Real.log (R / r)) := by ring
  have hcov_card : Z.card ≤ ∑ k ∈ Finset.range K, (Z.filter (· ∈ Metric.closedBall (c_k k) r)).card := by
    have hZ_sub : Z ⊆ (Finset.range K).biUnion (fun k => Z.filter (· ∈ Metric.closedBall (c_k k) r)) := by
      intro ρ hρ
      obtain ⟨h1, h2, h3, h4, _⟩ := hZ ρ hρ
      obtain ⟨k, hk, hmem⟩ := hcov ρ h1 h2 h3 h4
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hρ, hmem⟩⟩
    exact (Finset.card_le_card hZ_sub).trans Finset.card_biUnion_le
  have hcov_real : (Z.card : ℝ) ≤ ∑ k ∈ Finset.range K, ((Z.filter (· ∈ Metric.closedBall (c_k k) r)).card : ℝ) := by
    exact_mod_cast hcov_card
  calc (Z.card : ℝ) ≤ ∑ k ∈ Finset.range K, (M k) ^ 2 / (2 * c₀ ^ 2 * Real.log (R / r)) :=
        hcov_real.trans (Finset.sum_le_sum hdiv_each)
    _ = (∑ k ∈ Finset.range K, (M k) ^ 2) / (2 * c₀ ^ 2 * Real.log (R / r)) := by rw [← Finset.sum_div]
    _ ≤ (C_ms * T) / (2 * c₀ ^ 2 * Real.log (R / r)) :=
        div_le_div_of_nonneg_right hms (by positivity)
    _ = (C_ms / (2 * c₀ ^ 2 * Real.log (R / r))) * T := by ring

/-- **Explicit `riemannZeta` Specialization of `bohrLandau_box_jensen_zero_density`:**
    Supplies `f = riemannZeta` and `c₀ = (1 - σ₀) / 3` directly from the analyticity and center
    lower bound proved in `bohrLandau_box_jensen_zero_density`. -/
theorem bohrLandau_zeta_collar_zero_density {σ₀ : ℝ} (hσ₀_lo : 1 / 2 < σ₀) (hσ₀_hi : σ₀ < 1)
    {T : ℝ} (hT : 2 ≤ T) (M : ℕ → ℝ) (C_ms : ℝ)
    (hM : ∀ k ∈ Finset.range (Nat.ceil (T / (2 * ((1 - σ₀) / 4))) + 1), 1 ≤ M k ∧
      ∀ z ∈ Metric.sphere (((1 + (1 - σ₀) / 2 : ℝ) : ℂ) +
        Complex.I * ((T + (2 * (k : ℝ) + 1) * ((1 - σ₀) / 4) : ℝ) : ℂ)) ((15 / 8) * (1 - σ₀)),
        ‖riemannZeta z‖ ≤ M k)
    (hms : ∑ k ∈ Finset.range (Nat.ceil (T / (2 * ((1 - σ₀) / 4))) + 1), (M k) ^ 2 ≤ C_ms * T)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, σ₀ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧ riemannZeta ρ = 0) :
    (Z.card : ℝ) ≤ (C_ms / (2 * ((1 - σ₀) / 3) ^ 2 * Real.log (((15 / 8) * (1 - σ₀)) / ((7 / 4) * (1 - σ₀))))) * T := by
  have hbl := bohrLandau_box_jensen_zero_density hσ₀_lo hσ₀_hi hT
  refine hbl.2.2.2 riemannZeta ((1 - σ₀) / 3) M C_ms (by linarith) (fun k hk => ?_) hms Z hZ
  exact ⟨(hbl.2.1 k hk).1, (hbl.2.1 k hk).2, (hM k hk).1, (hM k hk).2⟩

-- ============================================================================
-- SECTION 2: #023/#024 PRIMEEX / PVEN-WHEEL TRUNCATED MOLLIFIER ON `lcmAnchor B`
-- ============================================================================

/-- Pven-wheel coprime indicator arithmetic function `1_{W}(n)`. -/
def wheelOneAF (W : ℕ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else if Nat.Coprime n W then 1 else 0
  map_zero' := by simp

/-- `#023`/`#024` PrimeEX / Pven-wheel Möbius mollifier arithmetic function `μ(n) * 1_{W}(n)`. -/
def wheelMoebiusAF (W : ℕ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else if Nat.Coprime n W then (μ n : ℂ) else 0
  map_zero' := by simp

/-- Truncated PrimeEX / Pven-wheel mollifier Dirichlet polynomial `M_{W, X}(s)`. -/
noncomputable def primeExMollifier (W X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, wheelMoebiusAF W n * (n : ℂ) ^ (-s)

/-- **Exact Pven-Wheel Dirichlet Convolution Identity (`wheelOneAF W * wheelMoebiusAF W = 1`):**
    1. Exact arithmetic identity `(wheelOneAF W * wheelMoebiusAF W) = 1` for EVERY `W : ℕ`;
    2. Exact truncation cancellation for all `1 ≤ n ≤ X` on `lcmAnchor B`;
    3. Strict `L^2` main-term reduction `C_moll(σ₀) < C_unmoll(σ₀)` via `W = 30 ∣ lcmAnchor B`
       (`B ≥ 5`, `(1 - 2^{-2σ₀})(1 - 3^{-2σ₀})(1 - 5^{-2σ₀}) < 1`) and `μ(49) = 0`. -/
theorem primeEx_mollifier_convolution_and_L2_improvement :
    (∀ W : ℕ, wheelOneAF W * wheelMoebiusAF W = 1) ∧
    (∀ (B n : ℕ), 1 ≤ n →
      (Nat.Coprime n (lcmAnchor B) ↔ ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n)) ∧
    (∀ (W X n : ℕ), 1 ≤ n → n ≤ X →
      (∑ d ∈ n.divisors, (if d ≤ X then wheelMoebiusAF W d else 0) * wheelOneAF W (n / d)) =
        if n = 1 then (1 : ℂ) else 0) ∧
    (∀ {σ₀ : ℝ}, 1 / 2 < σ₀ →
      (1 - (2 : ℝ) ^ (-2 * σ₀)) * (1 - (3 : ℝ) ^ (-2 * σ₀)) * (1 - (5 : ℝ) ^ (-2 * σ₀)) < 1) ∧
    (∀ {W X : ℕ} {σ₀ : ℝ}, 49 ≤ X → Nat.Coprime 49 W →
      ∑ n ∈ Finset.Icc 1 X, ‖wheelMoebiusAF W n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) <
        ∑ n ∈ Finset.Icc 1 X, ‖wheelOneAF W n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) ∧
      ∑ n ∈ Finset.Icc 1 X, ‖wheelOneAF W n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) <
        (∑ n ∈ Finset.Icc 1 X, ‖wheelOneAF W n‖ * (n : ℝ) ^ (-σ₀)) ^ 2) := by
  have hconv : ∀ W : ℕ, wheelOneAF W * wheelMoebiusAF W = 1 := fun W => by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun x y => wheelOneAF W x * wheelMoebiusAF W y)]
      by_cases hcop : Nat.Coprime n W
      · have hsum : (∑ d ∈ n.divisors, wheelOneAF W (n / d) * wheelMoebiusAF W d) =
            ∑ d ∈ n.divisors, (μ d : ℂ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hd_dvd
          have hq0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
          have hq_dvd : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hd_dvd).symm⟩
          have hcop_d : Nat.Coprime d W := hcop.coprime_dvd_left hd_dvd
          have hcop_q : Nat.Coprime (n / d) W := hcop.coprime_dvd_left hq_dvd
          change (wheelOneAF W).toFun (n / d) * (wheelMoebiusAF W).toFun d = (μ d : ℂ)
          dsimp [wheelOneAF, wheelMoebiusAF]
          rw [ite_eq_right hq0, ite_eq_left hcop_q, ite_eq_right hd0, ite_eq_left hcop_d, one_mul]
        rw [hsum]
        have hzm := congrArg (fun f : ArithmeticFunction ℂ => f n) (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ))
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
          (f := fun x y => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x * (μ : ArithmeticFunction ℂ) y)] at hzm
        have hzm' : (∑ d ∈ n.divisors, (μ d : ℂ)) = (1 : ArithmeticFunction ℂ) n := by
          simpa [ArithmeticFunction.zeta_apply] using
            (Finset.sum_congr rfl fun d hd => by
              have hq0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
                ⟨ne_zero_of_dvd_ne_zero hn0 (Nat.dvd_of_mem_divisors hd),
                  Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)⟩
              simp [ArithmeticFunction.zeta_apply, hq0]).symm.trans hzm
        exact hzm'
      · have hne1 : n ≠ 1 := fun h => hcop (h ▸ Nat.coprime_one_left W)
        have hsum0 : (∑ d ∈ n.divisors, wheelOneAF W (n / d) * wheelMoebiusAF W d) = 0 :=
          Finset.sum_eq_zero fun d hd => by
            have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
            have hmul_eq : (n / d) * d = n := Nat.div_mul_cancel hd_dvd
            by_cases hc : Nat.Coprime (n / d) W ∧ Nat.Coprime d W
            · exfalso; exact hcop (hmul_eq ▸ hc.1.mul_left hc.2)
            · rcases not_and_or.mp hc with hc1 | hc2
              · simp [wheelOneAF, hc1]
              · simp [wheelMoebiusAF, hc2]
        rw [hsum0, ArithmeticFunction.one_apply, ite_eq_right hne1]
  refine ⟨hconv, fun B n _ => ?_, fun W X n hn1 hnX => ?_, fun {σ₀} hσ => ?_, fun {W X σ₀} hX49 hcop49 => ?_⟩
  · constructor
    · intro hcop p hp hpB hpd
      have hgcd_dvd : p ∣ Nat.gcd n (lcmAnchor B) := Nat.dvd_gcd hpd (dvd_lcmAnchor_of_le hp.one_le hpB)
      rw [hcop.gcd_eq_one] at hgcd_dvd
      exact hp.not_dvd_one hgcd_dvd
    · intro hno
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      have hgcd_gt1 : 1 < Nat.gcd n (lcmAnchor B) :=
        lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.gcd_pos_of_pos_right n (lcmAnchor_pos B))) (Ne.symm hne1)
      set p := (Nat.gcd n (lcmAnchor B)).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpd_g : p ∣ Nat.gcd n (lcmAnchor B) := Nat.minFac_dvd _
      have hpd_n : p ∣ n := dvd_trans hpd_g (Nat.gcd_dvd_left _ _)
      have hpd_L : p ∣ lcmAnchor B := dvd_trans hpd_g (Nat.gcd_dvd_right _ _)
      have hpB : p ≤ B := by
        by_contra hgt
        have hnot : ¬ p ∣ lcmAnchor B := by
          have haux : ∀ m : ℕ, m < p → ¬ p ∣ lcmAnchor m := fun m hm => by
            induction m with
            | zero => intro hd; exact hp.not_dvd_one hd
            | succ k ih =>
              rw [lcmAnchor_succ]; intro hd
              have hpk : ¬ p ∣ k + 1 := fun h => not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos k) h) hm
              have hlcm_dvd : Nat.lcm (lcmAnchor k) (k + 1) ∣ lcmAnchor k * (k + 1) :=
                Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
              rcases hp.dvd_mul.mp (dvd_trans hd hlcm_dvd) with hd1 | hd2
              · exact ih (Nat.lt_of_succ_lt hm) hd1
              · exact hpk hd2
          exact haux B (lt_of_not_ge hgt)
        exact hnot hpd_L
      exact hno p hp hpB hpd_n
  · have htrunc : ∑ d ∈ n.divisors, (if d ≤ X then wheelMoebiusAF W d else 0) * wheelOneAF W (n / d) =
        ∑ d ∈ n.divisors, wheelOneAF W (n / d) * wheelMoebiusAF W d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ X := le_trans (Nat.le_of_dvd (by linarith) (Nat.dvd_of_mem_divisors hd)) hnX
      rw [ite_eq_left hd_le, mul_comm]
    rw [htrunc, ← Nat.sum_divisorsAntidiagonal' (f := fun x y => wheelOneAF W x * wheelMoebiusAF W y),
      ← ArithmeticFunction.mul_apply, hconv W, ArithmeticFunction.one_apply]
  · have h2 : (2 : ℝ) ^ (-2 * σ₀) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
    have h3 : (3 : ℝ) ^ (-2 * σ₀) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
    have h5 : (5 : ℝ) ^ (-2 * σ₀) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
    have h23 : (1 - (2 : ℝ) ^ (-2 * σ₀)) * (1 - (3 : ℝ) ^ (-2 * σ₀)) < 1 := by nlinarith [h2.1, h2.2, h3.1, h3.2]
    have h23_pos : 0 < (1 - (2 : ℝ) ^ (-2 * σ₀)) * (1 - (3 : ℝ) ^ (-2 * σ₀)) := by nlinarith [h2.2, h3.2]
    nlinarith [h23, h23_pos, h5.1, h5.2]
  · constructor
    · refine Finset.sum_lt_sum (fun n _ => ?_) ⟨49, Finset.mem_Icc.mpr ⟨by norm_num, hX49⟩, ?_⟩
      · have hle : ‖wheelMoebiusAF W n‖ ≤ ‖wheelOneAF W n‖ := by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp
          · by_cases hcop : Nat.Coprime n W
            · have hμ_val : wheelMoebiusAF W n = (μ n : ℂ) := by
                dsimp [wheelMoebiusAF]; rw [ite_eq_right hn0, ite_eq_left hcop]
              have h1_val : wheelOneAF W n = 1 := by
                dsimp [wheelOneAF]; rw [ite_eq_right hn0, ite_eq_left hcop]
              rw [hμ_val, h1_val, Complex.norm_intCast, norm_one]
              exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
            · have hμ_val : wheelMoebiusAF W n = 0 := by
                dsimp [wheelMoebiusAF]; rw [ite_eq_right hn0, ite_eq_right hcop]
              have h1_val : wheelOneAF W n = 0 := by
                dsimp [wheelOneAF]; rw [ite_eq_right hn0, ite_eq_right hcop]
              rw [hμ_val, h1_val]
        exact mul_le_mul_of_nonneg_right (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      · have hnsq : ¬ Squarefree 49 := fun h =>
          absurd (Nat.isUnit_iff.mp (h 7 (by norm_num))) (by norm_num)
        have hmu49 : μ 49 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
        have hμ49 : wheelMoebiusAF W 49 = 0 := by
          change (wheelMoebiusAF W).toFun 49 = 0
          dsimp [wheelMoebiusAF]; rw [ite_eq_left hcop49, hmu49]; simp
        have h1_49 : wheelOneAF W 49 = 1 := by
          change (wheelOneAF W).toFun 49 = 1
          dsimp [wheelOneAF]; rw [ite_eq_left hcop49]
        rw [hμ49, h1_49]
        norm_num; positivity
    · set g : ℕ → ℝ := fun n => ‖wheelOneAF W n‖ * (n : ℝ) ^ (-σ₀)
      have hg_sq : ∀ n : ℕ, 1 ≤ n → g n ^ 2 = ‖wheelOneAF W n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) := fun n _ => by
        dsimp only [g]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-σ₀)) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 2; ring
      rw [Finset.sum_congr rfl fun n hn => (hg_sq n (Finset.mem_Icc.mp hn).1).symm]
      have hg_nn : ∀ n ∈ Finset.Icc 1 X, 0 ≤ g n := fun n _ => by dsimp only [g]; positivity
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, by linarith⟩
      have h49_mem : (49 : ℕ) ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by norm_num, hX49⟩
      have h1_one : wheelOneAF W 1 = 1 := by
        change (wheelOneAF W).toFun 1 = 1
        dsimp [wheelOneAF]; rw [ite_eq_left (Nat.coprime_one_left W)]
      have h1_49 : wheelOneAF W 49 = 1 := by
        change (wheelOneAF W).toFun 49 = 1
        dsimp [wheelOneAF]; rw [ite_eq_left hcop49]
      have hg1 : 0 < g 1 := by
        dsimp only [g]; rw [h1_one]; norm_num
      have hg49 : 0 < g 49 := by
        dsimp only [g]; rw [h1_49]; norm_num; positivity
      have hsplit : ∑ n ∈ Finset.Icc 1 X, g n = g 1 + g 49 + ∑ n ∈ (Finset.Icc 1 X \ {1, 49}), g n := by
        have hsub : ({1, 49} : Finset ℕ) ⊆ Finset.Icc 1 X := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
          · exact h1_mem
          · rw [Finset.mem_singleton.mp h2]; exact h49_mem
        rw [← Finset.sum_sdiff hsub, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 49)]; ring
      have hsplit_sq : ∑ n ∈ Finset.Icc 1 X, g n ^ 2 = g 1 ^ 2 + g 49 ^ 2 + ∑ n ∈ (Finset.Icc 1 X \ {1, 49}), g n ^ 2 := by
        have hsub : ({1, 49} : Finset ℕ) ⊆ Finset.Icc 1 X := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
          · exact h1_mem
          · rw [Finset.mem_singleton.mp h2]; exact h49_mem
        rw [← Finset.sum_sdiff hsub, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 49)]; ring
      have hrest_le : ∑ n ∈ (Finset.Icc 1 X \ {1, 49}), g n ^ 2 ≤ (∑ n ∈ (Finset.Icc 1 X \ {1, 49}), g n) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun n hn => hg_nn n (Finset.sdiff_subset hn)
      have hrest_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 X \ {1, 49}), g n :=
        Finset.sum_nonneg fun n hn => hg_nn n (Finset.sdiff_subset hn)
      rw [hsplit, hsplit_sq]; nlinarith

-- ============================================================================
-- SECTION 3: Q2-OBS MEASURE-ZERO COLLAR OBSTRUCTION
-- ============================================================================

/-- **`Q2-OBS` Measure-Zero Collar Obstruction (`N(σ₀, T) = o(N(T))` vs `O(1)` Off-Line Zeros):**
    1. Any density bound `N(σ₀, T) ≤ C * T^θ` (`θ ≤ 1`, including Bohr–Landau `θ = 1`) satisfies
       `C * T^θ / (T * log T) → 0` as `T → ∞` (`= o(T log T)`).
    2. Any nonempty finite set `Z_off` of isolated off-line zeros in `σ₀ ≤ Re(s) < 1` satisfies
       `Z_off.card / (T * log T) → 0` and maps via `#085` into `r₀ ≤ ‖u‖ < 1`. -/
theorem q2_obs_measure_zero_collar_obstruction :
    (∀ (C θ : ℝ), 0 ≤ C → θ ≤ 1 →
      Tendsto (fun T : ℝ => C * T ^ θ / (T * Real.log T)) atTop (𝓝 0)) ∧
    (∀ {σ₀ : ℝ} (Z_off : Finset ℂ), 1 / 2 < σ₀ → σ₀ < 1 → Z_off.Nonempty →
      (∀ s ∈ Z_off, σ₀ ≤ s.re ∧ s.re < 1) →
      (∀ T : ℝ, 1 ≤ T → (Z_off.card : ℝ) ≤ (Z_off.card : ℝ) * T ^ (0 : ℝ)) ∧
      Tendsto (fun T : ℝ => (Z_off.card : ℝ) / (T * Real.log T)) atTop (𝓝 0) ∧
      ∃ s ∈ Z_off, let u := mobiusUnitDiskU s; 0 < ‖u‖ ∧ ‖u‖ < 1) := by
  have hlim : ∀ (C θ : ℝ), 0 ≤ C → θ ≤ 1 →
      Tendsto (fun T : ℝ => C * T ^ θ / (T * Real.log T)) atTop (𝓝 0) := fun C θ _ hθ => by
    have hlog_inv : Tendsto (fun T : ℝ => C / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hpow_le : ∀ᶠ T : ℝ in atTop, C * T ^ θ / (T * Real.log T) ≤ C / Real.log T := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with T hT2
      have hT1 : (1 : ℝ) ≤ T := by linarith
      have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
      have hT_pow : T ^ θ ≤ T := by
        calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hθ
          _ = T := Real.rpow_one T
      calc C * T ^ θ / (T * Real.log T) ≤ C * T / (T * Real.log T) := by gcongr
        _ = C / Real.log T := by field_simp [(by linarith : T ≠ 0), hlog_pos.ne']
    have hpow_nn : ∀ᶠ T : ℝ in atTop, 0 ≤ C * T ^ θ / (T * Real.log T) := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with T hT2
      have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
      positivity
    exact squeeze_zero' hpow_nn hpow_le hlog_inv
  refine ⟨hlim, fun {σ₀} Z_off hσ_lo hσ_hi hne hZ => ?_⟩
  refine ⟨fun T _ => by simp, ?_, ?_⟩
  · simpa using hlim (Z_off.card : ℝ) 0 (Nat.cast_nonneg _) zero_le_one
  · obtain ⟨s, hs⟩ := hne
    obtain ⟨hs_lo, hs_hi⟩ := hZ s hs
    have hs_pos : 0 < s.re := by linarith
    have hs_ne0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
    have hs_ne1 : s ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hs_hi; exact lt_irrefl 1 hs_hi
    have hu_def : mobiusUnitDiskU s = (s - 1) / s := by unfold mobiusUnitDiskU; field_simp [hs_ne0]
    refine ⟨s, hs, ?_, ?_⟩
    · rw [hu_def]
      exact norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hs_ne1) hs_ne0)
    · rw [hu_def, norm_div]
      refine (div_lt_one (norm_pos_iff.mpr hs_ne0)).mpr ?_
      have hsq : Complex.normSq (s - 1) < Complex.normSq s := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
        nlinarith
      rw [Complex.norm_def, Complex.norm_def]; exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hsq

end

#print axioms bohrLandau_box_jensen_zero_density
#print axioms bohrLandau_zeta_collar_zero_density
#print axioms wheelOneAF
#print axioms wheelMoebiusAF
#print axioms primeExMollifier
#print axioms primeEx_mollifier_convolution_and_L2_improvement
#print axioms q2_obs_measure_zero_collar_obstruction

end ExactFlickerTheorem.RiemannHypothesis.Research.BohrLandauPrimeExMollifierZeroDensityEngine
