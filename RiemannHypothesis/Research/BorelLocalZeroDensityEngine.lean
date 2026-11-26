module

public import RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BorelLocalZeroDensityEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel

@[expose] public section

/-!
# Borel–Carathéodory Local Zero-Density & Dyadic Annulus Engine (`GRH32`, Part 2a)

Provides:
1. `neg_logDeriv_LFunction_norm_le`: `‖-L'/L(s, ψ)‖ ≤ -ζ'/ζ(Re s)` for `1 < Re s`.
2. `dirichletL_bc_local_zero_density`: local zero-multiplicity bound on `closedBall (1 + i*y) r`
   (`0 < r ≤ 1 / 30`, `N ≥ 2`, `ψ ≠ 1`), giving `74 * r * L + 3` for `r ≥ 1 / L` and `74 * r * L + 77`
   uniformly.
3. `dirichletL_bc_full_disk_zero_density`: full-disk bound `400 * L` on
   `closedBall (1 + 1 / 30 + i*y) (11 / 24)`.
4. `dyadic_annulus_zero_sum_le`: dyadic shell tail bound for distant zeros `r_near ≤ ‖s₀ - ρ‖`.
-/

-- ============================================================================
-- SECTION 1: BOUND ON `-L'/L` & BOREL–CARATHÉODORY LOCAL ZERO-DENSITY
-- ============================================================================

/-- For any Dirichlet character `ψ` modulo `N ≥ 1` and `1 < s.re`, the norm of `-L'/L(s, ψ)`
    is bounded by `-ζ'/ζ(s.re)`. -/
public theorem neg_logDeriv_LFunction_norm_le {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ‖-deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
      (-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)).re := by
  have hs_re : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  rw [DirichletCharacter.LFunction_eq_LSeries ψ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hs,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re]
  have Hψ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs
  have Hζ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
  have Hζ_re := Complex.hasSum_re Hζ.hasSum
  unfold LSeries
  rw [← Hζ_re.tsum_eq]
  have hterm_norm : ∀ n : ℕ,
      ‖LSeries.term (fun k : ℕ => ψ (k : ZMod N) * (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ ≤
        (LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (s.re : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hre_term : ((((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          ((n : ℂ) ^ ((s.re : ℝ) : ℂ)))).re =
          ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hre_term]
      have hdiv_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re :=
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      calc ‖ψ (n : ZMod N)‖ * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re
          = ‖ψ (n : ZMod N)‖ * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re) := by ring
        _ ≤ 1 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re) :=
            mul_le_mul_of_nonneg_right (ψ.norm_le_one _) hdiv_nn
        _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := one_mul _
  exact (norm_tsum_le_tsum_norm Hψ.norm).trans (Hψ.norm.tsum_le_tsum hterm_norm Hζ_re.summable)

private lemma dirichletL_bc_at_point {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {r₀ y : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 30)
    (h_inv : 1 / r₀ ≤ 18 * Real.log ((N : ℝ) * (|y| + 3)))
    (R R₁ C_M : ℝ) (hR_pos : 0 < R) (hR_le : R ≤ 11 / 12) (hRR₁ : R < R₁)
    (h_M_eq : ∀ z ∈ Metric.closedBall ((1 + r₀ : ℂ) + Complex.I * y) R,
      (N : ℝ) * ‖z‖ / z.re ≤ C_M * (N : ℝ) * (|y| + 3))
    (h_C_le : C_M ≤ 10)
    (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall ((1 + r₀ : ℂ) + Complex.I * y) (R / 2) ∧
      DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
      (1 / (((1 + r₀ : ℂ) + Complex.I * y) - ρ)).re ≤
      (4 / R) * (15 / 2 : ℝ) * Real.log ((N : ℝ) * (|y| + 3)) + (1 / r₀ + 4) := by
  set L : ℝ := Real.log ((N : ℝ) * (|y| + 3))
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_arg_ge6 : (6 : ℝ) ≤ (N : ℝ) * (|y| + 3) := by nlinarith [abs_nonneg y]
  have hL_gt : (5 / 3 : ℝ) < L :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) hN_arg_ge6)
  have hL_pos : 0 < L := by linarith
  set s₀ : ℂ := ((1 + r₀ : ℝ) : ℂ) + Complex.I * (y : ℂ)
  set M : ℝ := C_M * (N : ℝ) * (|y| + 3)
  have hs₀_eq : ((1 + r₀ : ℂ) + Complex.I * y) = s₀ := by dsimp only [s₀]; push_cast; rfl
  have hs₀_re : s₀.re = 1 + r₀ := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) (Metric.ball s₀ R₁) :=
    (LFunction_analyticOnNhd_univ hψ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction ψ s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hs₀_gt1.le
  have hM : ∀ z ∈ Metric.closedBall s₀ R, ‖DirichletCharacter.LFunction ψ z‖ ≤ M := fun z hz => by
    have hcb : z ∈ Metric.closedBall ((1 + r₀ : ℂ) + Complex.I * y) R := by rwa [hs₀_eq]
    have hz_re : 0 < z.re := by
      have h1 := Complex.abs_re_le_norm (z - s₀)
      have h2 : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have h3 := (abs_le.mp (h1.trans h2)).1
      simp only [Complex.sub_re, hs₀_re] at h3
      linarith
    exact (LFunction_norm_le_of_re_pos hψ hz_re).trans (h_M_eq z hcb)
  have h_half : ∀ z ∈ Metric.closedBall s₀ (R / 2),
      DirichletCharacter.LFunction ψ z = 0 → z.re ≤ s₀.re := fun z _ hz0 => by
    by_contra hgt
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ)
      (by linarith [not_le.mp hgt]) hz0
  have hbc := borel_caratheodory_re_neg_logDeriv_le hR_pos hRR₁ hf hf0 hM h_half Z
    (fun ρ hρ => ⟨by rw [← hs₀_eq]; exact (hZ ρ hρ).1, (hZ ρ hρ).2⟩)
  have h_low : r₀ / (31 / 30 : ℝ) ≤ ‖DirichletCharacter.LFunction ψ s₀‖ := by
    have hge := LFunction_norm_ge_of_one_lt_re ψ hs₀_gt1
    rw [hs₀_re, add_sub_cancel_left] at hge
    exact (div_le_div_of_nonneg_left hr₀_pos.le (by linarith) (by linarith)).trans hge
  have hC_M_pos : 0 < C_M := by
    have hz := h_M_eq s₀ (by rw [hs₀_eq]; exact Metric.mem_closedBall_self hR_pos.le)
    have hs_ne : s₀ ≠ 0 := fun h0 => by
      have hre0 := congrArg Complex.re h0; simp [hs₀_re] at hre0; linarith
    have hs_pos : 0 < (N : ℝ) * ‖s₀‖ / s₀.re :=
      div_pos (mul_pos (by positivity) (norm_pos_iff.mpr hs_ne)) (by linarith)
    nlinarith [show 0 < (N : ℝ) * (|y| + 3) by positivity]
  have hratio_le : 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ ≤
      2 ^ 10 * ((N : ℝ) * (|y| + 3) * L) := by
    have h1 : 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ ≤
        2 * M / (r₀ / (31 / 30 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h_low
    have h2 : 2 * M / (r₀ / (31 / 30 : ℝ)) =
        2 * C_M * (31 / 30 : ℝ) * ((N : ℝ) * (|y| + 3)) * (1 / r₀) := by
      dsimp only [M]; field_simp [hr₀_pos.ne']
    rw [h2] at h1
    calc 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖
        ≤ 2 * C_M * (31 / 30 : ℝ) * ((N : ℝ) * (|y| + 3)) * (1 / r₀) := h1
      _ ≤ 2 * 10 * (31 / 30 : ℝ) * ((N : ℝ) * (|y| + 3)) * (18 * L) := by gcongr
      _ ≤ 2 ^ 10 * ((N : ℝ) * (|y| + 3) * L) := by
            have hnn : 0 ≤ (N : ℝ) * (|y| + 3) * L := by positivity
            nlinarith
  have hlog_le : Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖) ≤ (15 / 2 : ℝ) * L := by
    have h2M_pos : 0 < 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ :=
      div_pos (by positivity) (norm_pos_iff.mpr hf0)
    have harg_pos : 0 < (N : ℝ) * (|y| + 3) := by positivity
    calc Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖)
        ≤ Real.log (2 ^ 10 * ((N : ℝ) * (|y| + 3) * L)) := Real.log_le_log h2M_pos hratio_le
      _ = 10 * Real.log 2 + L + Real.log L := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul harg_pos.ne' hL_pos.ne',
            Real.log_pow, Nat.cast_ofNat]
          ring
      _ ≤ 10 * (7 / 10 : ℝ) + L + L / 2 := by
          gcongr
          · exact log_two_lt_seven_tenths.le
          · linarith [two_mul_log_le_self hL_pos]
      _ ≤ (15 / 2 : ℝ) * L := by linarith
  have hld_lb : -(1 / r₀ + 4) ≤ (-deriv (DirichletCharacter.LFunction ψ) s₀ /
      DirichletCharacter.LFunction ψ s₀).re := by
    have hnorm := neg_logDeriv_LFunction_norm_le ψ hs₀_gt1
    have hζ := re_neg_zeta_logDeriv_le_of_one_lt_le (σ := s₀.re) hs₀_gt1 (by linarith)
    rw [hs₀_re] at hnorm hζ
    rw [add_sub_cancel_left] at hζ
    have hre := Complex.abs_re_le_norm (-deriv (DirichletCharacter.LFunction ψ) s₀ /
      DirichletCharacter.LFunction ψ s₀)
    have := (abs_le.mp (hre.trans (hnorm.trans hζ))).1
    linarith
  have hmul_R : (4 / R) * Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖) ≤
      (4 / R) * (15 / 2 : ℝ) * L := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hre_tot : ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
      (1 / (s₀ - ρ)).re ≤ (4 / R) * (15 / 2 : ℝ) * L + (1 / r₀ + 4) := by
    calc ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
          (1 / (s₀ - ρ)).re
        ≤ (4 / R) * Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖) -
            (-deriv (DirichletCharacter.LFunction ψ) s₀ /
              DirichletCharacter.LFunction ψ s₀).re := by linarith [hbc]
      _ ≤ (4 / R) * (15 / 2 : ℝ) * L + (1 / r₀ + 4) := by linarith [hmul_R, hld_lb]
  rwa [hs₀_eq]

/-- Local Borel–Carathéodory zero-density bound for `DirichletCharacter.LFunction ψ` on
    `closedBall (1 + i*y) r` (`0 < r ≤ 1 / 30`, `N ≥ 2`, `ψ ≠ 1`). -/
public theorem dirichletL_bc_local_zero_density {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) (y : ℝ) {r : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1 / 30) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall ((1 : ℂ) + Complex.I * y) r ∧
      DirichletCharacter.LFunction ψ ρ = 0) :
    ((1 / Real.log ((N : ℝ) * (|y| + 3)) ≤ r →
        ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
          74 * r * Real.log ((N : ℝ) * (|y| + 3)) + 3)) ∧
      (∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
          74 * r * Real.log ((N : ℝ) * (|y| + 3)) + 77) := by
  set L : ℝ := Real.log ((N : ℝ) * (|y| + 3))
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hL_gt : (5 / 3 : ℝ) < L :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg y]))
  have hL_pos : 0 < L := by linarith
  have h_core : ∀ (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 / 30 → r ≤ r₀ → 1 / r₀ ≤ 18 * L →
      ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
        74 * r₀ * L + 2 + 8 * r₀ := by
    intro r₀ hr₀_pos hr₀_le hr_le0 hinv_r₀
    have hM_eq : ∀ z ∈ Metric.closedBall ((1 + r₀ : ℂ) + Complex.I * y) (5 / 6 : ℝ),
        (N : ℝ) * ‖z‖ / z.re ≤ 6 * (N : ℝ) * (|y| + 3) := fun z hz => by
      have hs₀_re : ((1 + r₀ : ℂ) + Complex.I * y).re = 1 + r₀ := by simp
      have hcb : ‖z - ((1 + r₀ : ℂ) + Complex.I * y)‖ ≤ 5 / 6 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre_d := (abs_le.mp ((Complex.abs_re_le_norm _).trans hcb)).1
      simp only [Complex.sub_re, hs₀_re] at hre_d
      have hz_re : (1 / 6 : ℝ) ≤ z.re := by linarith
      have hs₀_n : ‖(1 + r₀ : ℂ) + Complex.I * y‖ ≤ 1 + r₀ + |y| := by
        calc ‖(1 + r₀ : ℂ) + Complex.I * y‖
            ≤ ‖((1 + r₀ : ℝ) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := by
              rw [show (1 + r₀ : ℂ) = ((1 + r₀ : ℝ) : ℂ) by push_cast; rfl]; exact norm_add_le _ _
          _ = 1 + r₀ + |y| := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
                one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hz_n : ‖z‖ ≤ |y| + 3 := by
        calc ‖z‖ = ‖(z - ((1 + r₀ : ℂ) + Complex.I * y)) + ((1 + r₀ : ℂ) + Complex.I * y)‖ := by ring_nf
          _ ≤ ‖z - ((1 + r₀ : ℂ) + Complex.I * y)‖ + ‖(1 + r₀ : ℂ) + Complex.I * y‖ := norm_add_le _ _
          _ ≤ 5 / 6 + (1 + r₀ + |y|) := add_le_add hcb hs₀_n
          _ ≤ |y| + 3 := by linarith
      calc (N : ℝ) * ‖z‖ / z.re ≤ (N : ℝ) * (|y| + 3) / (1 / 6) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz_n (by positivity))
              (by norm_num) hz_re
        _ = 6 * (N : ℝ) * (|y| + 3) := by ring
    have hZ_cb : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall ((1 + r₀ : ℂ) + Complex.I * y) ((5 / 6 : ℝ) / 2) ∧
        DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ => by
      obtain ⟨hρ_cb, hρ_z⟩ := hZ ρ hρ
      have h1 : ‖ρ - ((1 : ℂ) + Complex.I * y)‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_cb
      refine ⟨?_, hρ_z⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖ρ - ((1 + r₀ : ℂ) + Complex.I * y)‖
          = ‖(ρ - ((1 : ℂ) + Complex.I * y)) - (r₀ : ℂ)‖ := by ring_nf
        _ ≤ ‖ρ - ((1 : ℂ) + Complex.I * y)‖ + ‖(r₀ : ℂ)‖ := norm_sub_le _ _
        _ ≤ r + r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; gcongr
        _ ≤ (5 / 6 : ℝ) / 2 := by linarith
    have hbc := dirichletL_bc_at_point hN2 hψ hr₀_pos hr₀_le hinv_r₀ (5 / 6) (11 / 12) 6
      (by norm_num) (by norm_num) (by norm_num) hM_eq (by norm_num) Z hZ_cb
    have hre_lb : ∀ ρ ∈ Z, 1 / (2 * r₀) ≤ (1 / (((1 + r₀ : ℂ) + Complex.I * y) - ρ)).re := fun ρ hρ => by
      have hρ_cb := (hZ ρ hρ).1
      have hρ_dist : ‖ρ - ((1 : ℂ) + Complex.I * y)‖ ≤ r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hρ_cb; linarith
      have hρ_re_le : ρ.re ≤ 1 := by
        by_contra hgt
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ)
          (by linarith [not_le.mp hgt]) (hZ ρ hρ).2
      set u : ℝ := 1 - ρ.re
      set v : ℝ := y - ρ.im
      have hu_nn : 0 ≤ u := by linarith
      have huv_sq : u ^ 2 + v ^ 2 ≤ r₀ ^ 2 := by
        have hsq : ‖ρ - ((1 : ℂ) + Complex.I * y)‖ ^ 2 ≤ r₀ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hρ_dist 2
        have hns : Complex.normSq (ρ - ((1 : ℂ) + Complex.I * y)) = u ^ 2 + v ^ 2 := by
          rw [Complex.normSq_apply]
          have hr : (ρ - ((1 : ℂ) + Complex.I * y)).re = -u := by simp [u]
          have hi : (ρ - ((1 : ℂ) + Complex.I * y)).im = -v := by simp [v]
          rw [hr, hi]; ring
        rwa [← Complex.normSq_eq_norm_sq, hns] at hsq
      have hdiff_re : (((1 + r₀ : ℂ) + Complex.I * y) - ρ).re = r₀ + u := by simp [u]; ring
      have hdiff_im : (((1 + r₀ : ℂ) + Complex.I * y) - ρ).im = v := by simp [v]
      have hns_diff : Complex.normSq (((1 + r₀ : ℂ) + Complex.I * y) - ρ) =
          (r₀ + u) ^ 2 + v ^ 2 := by rw [Complex.normSq_apply, hdiff_re, hdiff_im]; ring
      have hns_le : (r₀ + u) ^ 2 + v ^ 2 ≤ 2 * r₀ * (r₀ + u) := by nlinarith
      have hns_pos : 0 < (r₀ + u) ^ 2 + v ^ 2 := by nlinarith [hr₀_pos, hu_nn]
      rw [one_div (((1 + r₀ : ℂ) + Complex.I * y) - ρ), Complex.inv_re, hdiff_re, hns_diff,
        le_div_iff₀ hns_pos]
      calc 1 / (2 * r₀) * ((r₀ + u) ^ 2 + v ^ 2)
          ≤ 1 / (2 * r₀) * (2 * r₀ * (r₀ + u)) := mul_le_mul_of_nonneg_left hns_le (by positivity)
        _ = r₀ + u := by field_simp [hr₀_pos.ne']
    have hsum_lb : (1 / (2 * r₀)) *
        ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
        ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
          (1 / (((1 + r₀ : ℂ) + Complex.I * y) - ρ)).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      rw [mul_comm (1 / (2 * r₀))]
      exact mul_le_mul_of_nonneg_left (hre_lb ρ hρ) (Nat.cast_nonneg _)
    have hbound_tot := hsum_lb.trans hbc
    have hmul := mul_le_mul_of_nonneg_left hbound_tot (by positivity : 0 ≤ 2 * r₀)
    have hinv_cancel : (2 * r₀) * ((1 / (2 * r₀)) *
        ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ)) =
        ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) := by
      field_simp [hr₀_pos.ne']
    rw [hinv_cancel] at hmul
    have hrhs_alg : (2 * r₀) * ((4 / (5 / 6 : ℝ)) * (15 / 2 : ℝ) * L + (1 / r₀ + 4)) =
        72 * r₀ * L + 2 + 8 * r₀ := by field_simp [hr₀_pos.ne']; ring
    rw [hrhs_alg] at hmul
    have hr0L_nn : 0 ≤ r₀ * L := by positivity
    linarith
  refine ⟨fun hL_le => ?_, ?_⟩
  · have hinv : 1 / r ≤ 18 * L := (one_div_le_one_div_of_le (by positivity) hL_le).trans (by
      rw [one_div_one_div]; linarith)
    exact (h_core r hr_pos hr_le le_rfl hinv).trans (by linarith)
  · by_cases hL30 : L ≤ 30
    · have hr₀_inv : 1 / (1 / 30 : ℝ) ≤ 18 * L := by norm_num; linarith
      have hc := h_core (1 / 30) (by norm_num) le_rfl hr_le hr₀_inv
      have h130 : (1 / 30 : ℝ) ≤ 1 / L := by rw [one_div_le_one_div (by norm_num) hL_pos]; linarith
      have h74 : 74 * (1 / 30 : ℝ) * L ≤ 74 * (1 / L) * L := by gcongr
      rw [mul_assoc 74 (1 / L) L, one_div_mul_cancel hL_pos.ne', mul_one] at h74
      linarith [show 0 ≤ 74 * r * L by positivity]
    · have h30L : 30 < L := lt_of_not_ge hL30
      by_cases hrL : 1 / L ≤ r
      · have hinv : 1 / r ≤ 18 * L := (one_div_le_one_div_of_le (by positivity) hrL).trans (by
          rw [one_div_one_div]; linarith)
        exact (h_core r hr_pos hr_le le_rfl hinv).trans (by linarith)
      · have hr_lt : r < 1 / L := lt_of_not_ge hrL
        have hL_le30 : 1 / L ≤ 1 / 30 := by rw [one_div_le_one_div hL_pos (by norm_num)]; linarith
        have hinv : 1 / (1 / L) ≤ 18 * L := by rw [one_div_one_div]; linarith
        have hc := h_core (1 / L) (by positivity) hL_le30 hr_lt.le hinv
        rw [mul_assoc 74, one_div_mul_cancel hL_pos.ne', mul_one] at hc
        linarith [show 0 ≤ 74 * r * L by positivity]

/-- Full-disk BC zero-multiplicity bound on `closedBall (1 + 1/30 + i*y) (11 / 24)` (`R = 11 / 12`),
    yielding `∑ ρ ∈ Z, ord(ρ) ≤ 400 * Real.log (N * (|y| + 3))`. -/
public theorem dirichletL_bc_full_disk_zero_density {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) (y : ℝ) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall ((1 + 1 / 30 : ℂ) + Complex.I * y) (11 / 24 : ℝ) ∧
      DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
      400 * Real.log ((N : ℝ) * (|y| + 3)) := by
  set L : ℝ := Real.log ((N : ℝ) * (|y| + 3))
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hL_gt : (5 / 3 : ℝ) < L :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg y]))
  have hM_eq : ∀ z ∈ Metric.closedBall ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) (11 / 12 : ℝ),
      (N : ℝ) * ‖z‖ / z.re ≤ 10 * (N : ℝ) * (|y| + 3) := fun z hz => by
    have hs₀_re : ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y).re = 1 + 1 / 30 := by simp
    have hcb : ‖z - ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y)‖ ≤ 11 / 12 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre_d := (abs_le.mp ((Complex.abs_re_le_norm _).trans hcb)).1
    simp only [Complex.sub_re, hs₀_re] at hre_d
    have hz_re : (7 / 60 : ℝ) ≤ z.re := by linarith
    have hs₀_n : ‖(1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y‖ ≤ 1 + 1 / 30 + |y| := by
      calc ‖(1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y‖
          ≤ ‖((1 + 1 / 30 : ℝ) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := by
            rw [show (1 + (1 / 30 : ℝ) : ℂ) = ((1 + 1 / 30 : ℝ) : ℂ) by push_cast; rfl]
            exact norm_add_le _ _
        _ = 1 + 1 / 30 + |y| := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz_n : ‖z‖ ≤ |y| + 3 := by
      calc ‖z‖ = ‖(z - ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y)) +
            ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y)‖ := by ring_nf
        _ ≤ ‖z - ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y)‖ +
            ‖(1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y‖ := norm_add_le _ _
        _ ≤ 11 / 12 + (1 + 1 / 30 + |y|) := add_le_add hcb hs₀_n
        _ ≤ |y| + 3 := by linarith
    calc (N : ℝ) * ‖z‖ / z.re ≤ (N : ℝ) * (|y| + 3) / (7 / 60) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz_n (by positivity))
            (by norm_num) hz_re
      _ ≤ 10 * (N : ℝ) * (|y| + 3) := by
          have hnn : 0 ≤ (N : ℝ) * (|y| + 3) := by positivity
          linarith
  have hinv : 1 / (1 / 30 : ℝ) ≤ 18 * L := by norm_num; linarith
  have hZ' : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) ((11 / 12 : ℝ) / 2) ∧
      DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ => by
    have h1 := hZ ρ hρ
    rw [show ((11 / 12 : ℝ) / 2) = 11 / 24 by norm_num]
    simpa [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div] using h1
  have hbc := dirichletL_bc_at_point hN2 hψ (by norm_num) le_rfl hinv (11 / 12) (23 / 24) 10
    (by norm_num) (by norm_num) (by norm_num) hM_eq le_rfl Z hZ'
  have hre_lb : ∀ ρ ∈ Z, (1 / 7 : ℝ) ≤
      (1 / (((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) - ρ)).re := fun ρ hρ => by
    have hρ_dist : ‖(((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) - ρ)‖ ≤ 11 / 24 := by
      have h1 := (hZ ρ hρ).1
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at h1
      simpa using h1
    have hρ_re_le : ρ.re ≤ 1 := by
      by_contra hgt
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ)
        (by linarith [not_le.mp hgt]) (hZ ρ hρ).2
    have hdiff_re : (1 / 30 : ℝ) ≤ (((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) - ρ).re := by
      simp
      linarith
    have hns_pos : 0 < Complex.normSq (((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) - ρ) := by
      rw [Complex.normSq_pos]; intro h0; rw [h0, Complex.zero_re] at hdiff_re; linarith
    have hns_le : Complex.normSq (((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) - ρ) ≤ (11 / 24) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hρ_dist 2
    rw [one_div (((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) - ρ), Complex.inv_re, le_div_iff₀ hns_pos]
    calc (1 / 7 : ℝ) * Complex.normSq (((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) - ρ)
        ≤ (1 / 7 : ℝ) * (11 / 24) ^ 2 := mul_le_mul_of_nonneg_left hns_le (by norm_num)
      _ ≤ 1 / 30 := by norm_num
      _ ≤ _ := hdiff_re
  have hsum_lb : (1 / 7 : ℝ) *
      ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
      (4 / (11 / 12 : ℝ)) * (15 / 2 : ℝ) * L + (1 / (1 / 30 : ℝ) + 4) := by
    calc (1 / 7 : ℝ) * ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ)
        = ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) * (1 / 7 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ Z, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
            (1 / (((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) - ρ)).re :=
          Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hre_lb ρ hρ) (Nat.cast_nonneg _)
      _ ≤ (4 / (11 / 12 : ℝ)) * (15 / 2 : ℝ) * L + (1 / (1 / 30 : ℝ) + 4) := hbc
  linarith

-- ============================================================================
-- SECTION 2: DYADIC ANNULUS TAIL BOUND FOR DISTANT ZEROS
-- ============================================================================

private lemma geom_sum_half_le (n : ℕ) : (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j =
        1 + (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
      rw [Finset.sum_range_succ']
      simp [Finset.mul_sum, pow_succ']
      ring
    linarith

/-- **Dyadic-Annulus Zero-Sum Tail Bound:**
    For `0 < δ ≤ 1 / 120`, `3 * δ ≤ r_near`, and any `Z_all ⊆ closedBall ((1 + δ) + I * y) (5 / 12)`
    satisfying the local BC density and full-disk bound `400 * L`, for every `k ≥ 1`, the distant-zero
    power sum over `Z_far := Z_all.filter (fun ρ => r_near ≤ ‖s₀ - ρ‖)` obeys
    `∑ ρ ∈ Z_far, m ρ * ‖δ / (s₀ - ρ)‖ ^ (k + 1) ≤`
    `350 * (r_near * L) * (δ / r_near) ^ (k + 1) + 154 * (δ / r_near) ^ (k + 1) + 400 * L * (40 * δ) ^ (k + 1)`. -/
public theorem dyadic_annulus_zero_sum_le {δ r_near L y : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 120) (hr_near : 3 * δ ≤ r_near) (hL_pos : 0 < L)
    (Z_all : Finset ℂ) (m : ℂ → ℝ) (hm_nn : ∀ ρ ∈ Z_all, 0 ≤ m ρ)
    (h_local : ∀ r : ℝ, 0 < r → r ≤ 1 / 30 →
      ∑ ρ ∈ Z_all.filter (fun ρ => ρ ∈ Metric.closedBall ((1 : ℂ) + Complex.I * y) r), m ρ ≤
        74 * r * L + 77)
    (h_full : ∑ ρ ∈ Z_all, m ρ ≤ 400 * L)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ ρ ∈ Z_all.filter (fun ρ => r_near ≤ ‖((1 + δ : ℂ) + Complex.I * y) - ρ‖),
        m ρ * ‖(δ : ℂ) / (((1 + δ : ℂ) + Complex.I * y) - ρ)‖ ^ (k + 1) ≤
      350 * (r_near * L) * (δ / r_near) ^ (k + 1) + 154 * (δ / r_near) ^ (k + 1) +
        400 * L * (40 * δ) ^ (k + 1) := by
  set s₀ : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * (y : ℂ)
  have hs₀_eq : ((1 + δ : ℂ) + Complex.I * y) = s₀ := by dsimp only [s₀]; push_cast; rfl
  rw [hs₀_eq]
  set Z_far : Finset ℂ := Z_all.filter (fun ρ => r_near ≤ ‖s₀ - ρ‖)
  set Z_mid : Finset ℂ := Z_far.filter (fun ρ => ‖s₀ - ρ‖ < 1 / 40)
  set Z_out : Finset ℂ := Z_far.filter (fun ρ => 1 / 40 ≤ ‖s₀ - ρ‖)
  have hdisj_mo : Disjoint Z_mid Z_out :=
    Finset.disjoint_filter.mpr fun ρ _ h1 h2 => not_lt.mpr h2 h1
  have hunion_mo : Z_mid ∪ Z_out = Z_far := by
    ext ρ; simp only [Z_mid, Z_out, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge ‖s₀ - ρ‖ (1 / 40 : ℝ) with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h1⟩]
  rw [← hunion_mo, Finset.sum_union hdisj_mo]
  have hr_near_pos : 0 < r_near := by linarith
  have hZ_out_le : ∑ ρ ∈ Z_out, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) ≤
      400 * L * (40 * δ) ^ (k + 1) := by
    have hterm : ∀ ρ ∈ Z_out, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) ≤
        m ρ * (40 * δ) ^ (k + 1) := fun ρ hρ => by
      have hρ_far := (Finset.mem_filter.mp hρ).1
      have hρ_all := (Finset.mem_filter.mp hρ_far).1
      have hlb : (1 / 40 : ℝ) ≤ ‖s₀ - ρ‖ := (Finset.mem_filter.mp hρ).2
      have hdiv : ‖(δ : ℂ) / (s₀ - ρ)‖ ≤ 40 * δ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        exact (div_le_div_of_nonneg_left hδ_pos.le (by norm_num) hlb).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiv _) (hm_nn ρ hρ_all)
    calc ∑ ρ ∈ Z_out, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1)
        ≤ ∑ ρ ∈ Z_out, m ρ * (40 * δ) ^ (k + 1) := Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ Z_out, m ρ) * (40 * δ) ^ (k + 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ ρ ∈ Z_all, m ρ) * (40 * δ) ^ (k + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun ρ hρ => (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1)
            fun ρ hρ _ => hm_nn ρ hρ
      _ ≤ 400 * L * (40 * δ) ^ (k + 1) := mul_le_mul_of_nonneg_right h_full (by positivity)
  have hN_arch : ∃ N_s : ℕ, (1 / 40 : ℝ) ≤ (2 : ℝ) ^ N_s * r_near := by
    obtain ⟨N_s, hN_s⟩ := pow_unbounded_of_one_lt ((1 / 40 : ℝ) / r_near) (by norm_num : (1 : ℝ) < 2)
    exact ⟨N_s, (div_lt_iff₀ hr_near_pos).mp hN_s |>.le⟩
  obtain ⟨N_s, hN_s⟩ := hN_arch
  set S : ℕ → Finset ℂ := fun n =>
    Z_mid.filter (fun ρ => (2 : ℝ) ^ n * r_near ≤ ‖s₀ - ρ‖ ∧ ‖s₀ - ρ‖ < (2 : ℝ) ^ (n + 1) * r_near)
  have hS_disj : Pairwise (fun i j => Disjoint (S i) (S j)) := fun i j hij =>
    Finset.disjoint_filter.mpr fun ρ _ hi hj => by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
        linarith [mul_le_mul_of_nonneg_right hpow hr_near_pos.le]
      · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hgt
        linarith [mul_le_mul_of_nonneg_right hpow hr_near_pos.le]
  have hZ_mid_eq : Z_mid = (Finset.range N_s).biUnion S := by
    ext ρ; simp only [Finset.mem_biUnion, Finset.mem_range, S, Z_mid, Z_far, Finset.mem_filter]
    constructor
    · intro hρ
      have hge0 : (2 : ℝ) ^ 0 * r_near ≤ ‖s₀ - ρ‖ := by simpa using hρ.1.2
      have hlt_N : ‖s₀ - ρ‖ < (2 : ℝ) ^ N_s * r_near := hρ.2.trans_le hN_s
      have hN_pos : 0 < N_s := by
        by_contra h0
        rw [Nat.eq_zero_of_not_pos h0, pow_zero, one_mul] at hlt_N
        linarith
      let P_set := (Finset.range N_s).filter (fun n => (2 : ℝ) ^ n * r_near ≤ ‖s₀ - ρ‖)
      have hP_ne : P_set.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, hge0⟩⟩
      obtain ⟨n, hnP, hnmax⟩ := Finset.exists_max_image P_set id hP_ne
      have hn_mem := Finset.mem_filter.mp hnP
      have hn_lt : n < N_s := Finset.mem_range.mp hn_mem.1
      refine ⟨n, hn_lt, hρ, hn_mem.2, ?_⟩
      by_contra hnot
      have hge1 := not_lt.mp hnot
      rcases eq_or_lt_of_le (show n + 1 ≤ N_s from hn_lt) with heq | hlt1
      · rw [heq] at hge1; linarith
      · have hmem1 : n + 1 ∈ P_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1, hge1⟩
        have := hnmax (n + 1) hmem1
        dsimp only [id] at this; lia
    · rintro ⟨_, _, hρ, _, _⟩; exact hρ
  have hZ_mid_sum : ∑ ρ ∈ Z_mid, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) =
      ∑ n ∈ Finset.range N_s, ∑ ρ ∈ S n, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) := by
    conv_lhs => rw [hZ_mid_eq, Finset.sum_biUnion fun i _ j _ hij => hS_disj hij]
  have hshell : ∀ n : ℕ, ∑ ρ ∈ S n, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) ≤
      ((350 / 2 : ℝ) * (r_near * L) * (1 / 2 : ℝ) ^ n +
        77 * (1 / 2 : ℝ) ^ n) * (δ / r_near) ^ (k + 1) := fun n => by
    set r_n : ℝ := min ((7 / 3 : ℝ) * (2 : ℝ) ^ n * r_near) (1 / 30)
    have hr_n_pos : 0 < r_n := lt_min (by positivity) (by norm_num)
    have hr_n_le : r_n ≤ 1 / 30 := min_le_right _ _
    have hS_sub : S n ⊆ Z_all.filter (fun ρ => ρ ∈ Metric.closedBall ((1 : ℂ) + Complex.I * y) r_n) := by
      intro ρ hρ
      have hρ_mid := (Finset.mem_filter.mp hρ).1
      have hρ_far := (Finset.mem_filter.mp hρ_mid).1
      have hρ_all := (Finset.mem_filter.mp hρ_far).1
      have hρ_lt_40 : ‖s₀ - ρ‖ < 1 / 40 := (Finset.mem_filter.mp hρ_mid).2
      have hρ_lt_shell : ‖s₀ - ρ‖ < (2 : ℝ) ^ (n + 1) * r_near := (Finset.mem_filter.mp hρ).2.2
      refine Finset.mem_filter.mpr ⟨hρ_all, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdist_eq : ρ - ((1 : ℂ) + Complex.I * y) = (δ : ℂ) - (s₀ - ρ) := by
        dsimp only [s₀]; push_cast; ring
      have hnorm_le : ‖ρ - ((1 : ℂ) + Complex.I * y)‖ ≤ δ + ‖s₀ - ρ‖ := by
        rw [hdist_eq]
        calc ‖(δ : ℂ) - (s₀ - ρ)‖ ≤ ‖(δ : ℂ)‖ + ‖s₀ - ρ‖ := norm_sub_le _ _
          _ = δ + ‖s₀ - ρ‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      refine hnorm_le.trans (le_min ?_ ?_)
      · calc δ + ‖s₀ - ρ‖ ≤ r_near / 3 + (2 : ℝ) ^ (n + 1) * r_near := by linarith
          _ = (2 : ℝ) * (2 : ℝ) ^ n * r_near + (1 / 3 : ℝ) * r_near := by rw [pow_succ']; ring
          _ ≤ (2 : ℝ) * (2 : ℝ) ^ n * r_near + (1 / 3 : ℝ) * ((2 : ℝ) ^ n * r_near) := by
              gcongr; nlinarith
          _ = (7 / 3 : ℝ) * (2 : ℝ) ^ n * r_near := by ring
      · linarith
    have hcount_le : ∑ ρ ∈ S n, m ρ ≤ 74 * r_n * L + 77 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ hρ _ =>
        hm_nn ρ (Finset.mem_filter.mp hρ).1).trans (h_local r_n hr_n_pos hr_n_le)
    have hr_n_ub : 74 * r_n * L ≤ (350 / 2 : ℝ) * (2 : ℝ) ^ n * (r_near * L) := by
      have h1 : r_n ≤ (7 / 3 : ℝ) * (2 : ℝ) ^ n * r_near := min_le_left _ _
      calc 74 * r_n * L ≤ 74 * ((7 / 3 : ℝ) * (2 : ℝ) ^ n * r_near) * L := by gcongr
        _ = (518 / 3 : ℝ) * (2 : ℝ) ^ n * (r_near * L) := by ring
        _ ≤ (350 / 2 : ℝ) * (2 : ℝ) ^ n * (r_near * L) := by
            have hnn : 0 ≤ (2 : ℝ) ^ n * (r_near * L) := by positivity
            linarith
    have hterm_le : ∀ ρ ∈ S n, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) ≤
        m ρ * ((δ / r_near) ^ (k + 1) * (2 : ℝ) ^ (-(n * (k + 1) : ℤ))) := fun ρ hρ => by
      have hρ_all := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1).1
      have hlb : (2 : ℝ) ^ n * r_near ≤ ‖s₀ - ρ‖ := (Finset.mem_filter.mp hρ).2.1
      have hdiv : ‖(δ : ℂ) / (s₀ - ρ)‖ ≤ (δ / r_near) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        calc δ / ‖s₀ - ρ‖ ≤ δ / ((2 : ℝ) ^ n * r_near) :=
              div_le_div_of_nonneg_left hδ_pos.le (by positivity) hlb
          _ = (δ / r_near) * ((2 : ℝ) ^ n)⁻¹ := by ring
          _ = (δ / r_near) * (2 : ℝ) ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast]
      have hpow_le : ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) ≤
          (δ / r_near) ^ (k + 1) * (2 : ℝ) ^ (-(n * (k + 1) : ℤ)) := by
        calc ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1)
            ≤ ((δ / r_near) * (2 : ℝ) ^ (-(n : ℤ))) ^ (k + 1) :=
              pow_le_pow_left₀ (norm_nonneg _) hdiv _
          _ = (δ / r_near) ^ (k + 1) * ((2 : ℝ) ^ (-(n : ℤ))) ^ (k + 1) := mul_pow _ _ _
          _ = (δ / r_near) ^ (k + 1) * (2 : ℝ) ^ (-(n * (k + 1) : ℤ)) := by
              congr 1; rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      exact mul_le_mul_of_nonneg_left hpow_le (hm_nn ρ hρ_all)
    have h2_inv_k1 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n * (k + 1) : ℤ)) ≤ (1 / 2 : ℝ) ^ n := by
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      calc (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n * (k + 1) : ℤ))
          = (2 : ℝ) ^ (n : ℤ) * (2 : ℝ) ^ (-(n * (k + 1) : ℤ)) := by rw [zpow_natCast]
        _ = (2 : ℝ) ^ ((n : ℤ) - (n * (k + 1) : ℤ)) := by rw [← zpow_add₀ two_ne_zero]; ring_nf
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
            refine zpow_le_zpow_right₀ (by norm_num) ?_
            nlinarith [show (0 : ℤ) ≤ n from Int.natCast_nonneg n]
        _ = (1 / 2 : ℝ) ^ n := by rw [one_div, zpow_neg, zpow_natCast, inv_pow]
    have h2_inv_k0 : (2 : ℝ) ^ (-(n * (k + 1) : ℤ)) ≤ (1 / 2 : ℝ) ^ n := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ (-(n * (k + 1) : ℤ))
          ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n * (k + 1) : ℤ)) := by
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(n * (k + 1) : ℤ)) by positivity]
        _ ≤ (1 / 2 : ℝ) ^ n := h2_inv_k1
    calc ∑ ρ ∈ S n, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1)
        ≤ ∑ ρ ∈ S n, m ρ * ((δ / r_near) ^ (k + 1) * (2 : ℝ) ^ (-(n * (k + 1) : ℤ))) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ ρ ∈ S n, m ρ) * ((δ / r_near) ^ (k + 1) * (2 : ℝ) ^ (-(n * (k + 1) : ℤ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((350 / 2 : ℝ) * (2 : ℝ) ^ n * (r_near * L) + 77) *
            ((δ / r_near) ^ (k + 1) * (2 : ℝ) ^ (-(n * (k + 1) : ℤ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((350 / 2 : ℝ) * (r_near * L) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n * (k + 1) : ℤ))) +
            77 * (2 : ℝ) ^ (-(n * (k + 1) : ℤ))) * (δ / r_near) ^ (k + 1) := by ring
      _ ≤ ((350 / 2 : ℝ) * (r_near * L) * (1 / 2 : ℝ) ^ n +
            77 * (1 / 2 : ℝ) ^ n) * (δ / r_near) ^ (k + 1) := by gcongr
  have hmid_le : ∑ ρ ∈ Z_mid, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) ≤
      350 * (r_near * L) * (δ / r_near) ^ (k + 1) + 154 * (δ / r_near) ^ (k + 1) := by
    rw [hZ_mid_sum]
    calc ∑ n ∈ Finset.range N_s, ∑ ρ ∈ S n, m ρ * ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1)
        ≤ ∑ n ∈ Finset.range N_s, ((350 / 2 : ℝ) * (r_near * L) * (1 / 2 : ℝ) ^ n +
            77 * (1 / 2 : ℝ) ^ n) * (δ / r_near) ^ (k + 1) :=
          Finset.sum_le_sum fun n _ => hshell n
      _ = ((350 / 2 : ℝ) * (r_near * L) + 77) *
            (∑ n ∈ Finset.range N_s, (1 / 2 : ℝ) ^ n) * (δ / r_near) ^ (k + 1) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ ((350 / 2 : ℝ) * (r_near * L) + 77) * 2 * (δ / r_near) ^ (k + 1) := by
          gcongr; exact geom_sum_half_le N_s
      _ = 350 * (r_near * L) * (δ / r_near) ^ (k + 1) + 154 * (δ / r_near) ^ (k + 1) := by ring
  linarith

#print axioms neg_logDeriv_LFunction_norm_le
#print axioms dirichletL_bc_local_zero_density
#print axioms dirichletL_bc_full_disk_zero_density
#print axioms dyadic_annulus_zero_sum_le

end
end ExactFlickerTheorem.RiemannHypothesis.Research.BorelLocalZeroDensityEngine
