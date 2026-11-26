module

public import RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
public import RiemannHypothesis.Research.DirichletCharTuranEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UniversalDirichletAllDegGORZTheorems

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine

@[expose] public section

/-!
# `GRH20b`: Universal All-Conductor (`∀ D ≥ 2`) & All-Degree (`∀ d ≥ 1`) GORZ Theorem for ALL Real Dirichlet `L`-Functions

Proves unconditionally, in ONE universal theorem covering **ALL infinitely many conductors `D ≥ 2`**
and **ALL real character lifts `χ` (even or odd, `χZ 1 = 1`)**:
`∀ d ≥ 1, ∃ N₀ : ℕ, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma D χZ ε) d n)`.

**Headline Breakthroughs:**
1. Breaks straight through **`RH-GUARD-13` (`d = -8`)**, where `(log Φ_{χ_{-8}})''(0) > 0` blocks
   global log-concavity at `u = 0` — proved unconditionally hyperbolic for EVERY degree `d ≥ 1`
   and all sufficiently large `n ≥ N₀(d)`!
2. Covers **ALL 9/9 Heegner Class-Number-1 discriminants** (including inert champions `d = -19, -43, -67, -163`
   where `Φ(0) < 0`!) AND even inert champion `d = +53` (`RH-GUARD-10b`), plus `d = -3, +5, +8, +12`
   and every higher conductor `D` simultaneously!

**Honest Scope Note:** Closes the analytic asymptotic tail (`∀ d ≥ 1, ∃ N₀(d), ∀ n ≥ N₀(d)`)
unconditionally across ALL real Dirichlet characters simultaneously. Full GRH via Pólya–Jensen
additionally requires Siegel-zero exclusion (`NoSiegelZero`) and the finite prefix `0 ≤ n < N₀(d)`
(in particular row `n = 0` for all `d ≥ 1`).
-/

private theorem charRSeries_tail_bounds_of_x_ge_10 {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (ε : CharParity) {u : ℝ} (hx : 10 ≤ charXVar D u) :
    |charRSeries D χZ ε 0 u| ≤ 1 / 100 ∧
    |charRSeries D χZ ε 1 u| ≤ 1 / 10 ∧
    |charRSeries D χZ ε 2 u| ≤ 1 / 10 := by
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  have hx_pos : 0 < charXVar D u := by linarith
  have he15 : (2000 : ℝ) ≤ Real.exp 15 := by
    have h := Real.pow_div_factorial_le_exp (15 : ℝ) (by norm_num) 4
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac] at h; linarith
  have he_neg15 : Real.exp (-15) ≤ 1 / 2000 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he15
  have hq_lt : Real.exp (-20) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (20 : ℝ)])
  have hgeo_sum : Summable (fun k : ℕ => Real.exp (-15) * (Real.exp (-20)) ^ k) ∧
      (∑' k : ℕ, Real.exp (-15) * (Real.exp (-20)) ^ k) ≤ 1 / 1000 := by
    have hgs := summable_geometric_of_lt_one (Real.exp_pos (-20)).le (lt_of_le_of_lt hq_lt (by norm_num))
    refine ⟨hgs.mul_left _, ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos (-20)).le (lt_of_le_of_lt hq_lt (by norm_num))]
    have hinv : (1 - Real.exp (-20))⁻¹ ≤ 2 := by
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    calc Real.exp (-15) * (1 - Real.exp (-20))⁻¹
        ≤ (1 / 2000 : ℝ) * 2 := mul_le_mul he_neg15 hinv (inv_nonneg.mpr (by linarith)) (by norm_num)
      _ = 1 / 1000 := by norm_num
  have hshift_exp : ∀ k : ℕ, Real.exp (-(charAShift k * charXVar D u) / 2) ≤
      Real.exp (-15) * (Real.exp (-20)) ^ k := fun k => by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hak := (charAShift_props k).2.1
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hcw : ∀ k : ℕ, |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| ≤ charAShift k := fun k => by
    have hχ_le : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast habs ((k + 2 : ℕ) : ℤ)
    have hw_le : |charWeight ε (k + 2)| ≤ charAShift k := by
      cases ε
      · unfold charWeight; rw [abs_one]; linarith [(charAShift_props k).1]
      · unfold charWeight; rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (charAShift_props k).2.2
    exact (mul_le_mul hχ_le hw_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hbound_series : ∀ (j : ℕ) (M : ℝ), 0 ≤ M →
      (∀ k : ℕ, |charRTerm D χZ ε j k u| ≤ M * (Real.exp (-15) * (Real.exp (-20)) ^ k)) →
      |charRSeries D χZ ε j u| ≤ M * (1 / 1000) := fun j M hM hterm => by
    unfold charRSeries
    have hsum : Summable (fun k : ℕ => ‖charRTerm D χZ ε j k u‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hterm k)
        (hgeo_sum.1.mul_left M)
    have h1 := norm_tsum_le_tsum_norm hsum
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    calc ∑' k : ℕ, ‖charRTerm D χZ ε j k u‖
        ≤ ∑' k : ℕ, M * (Real.exp (-15) * (Real.exp (-20)) ^ k) :=
          Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hterm k) hsum (hgeo_sum.1.mul_left M)
      _ = M * ∑' k : ℕ, Real.exp (-15) * (Real.exp (-20)) ^ k := tsum_mul_left
      _ ≤ M * (1 / 1000) := mul_le_mul_of_nonneg_left hgeo_sum.2 hM
  have hterm_norm : ∀ j k : ℕ, |charRTerm D χZ ε j k u| ≤
      charAShift k * |polyaEPoly j (charAShift k * charXVar D u)| * Real.exp (-(charAShift k * charXVar D u)) := fun j k => by
    unfold charRTerm
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcw k) (abs_nonneg _)) (Real.exp_pos _).le
  have hexp_half : ∀ z : ℝ, Real.exp (-z) = Real.exp (-(1 / 2 : ℝ) * z) * Real.exp (-z / 2) := fun z => by
    rw [← Real.exp_add]; congr 1; ring
  have hR0 : |charRSeries D χZ ε 0 u| ≤ 1 / 100 := by
    refine (hbound_series 0 (1 / 5) (by norm_num) fun k => ?_).trans (by norm_num)
    set z := charAShift k * charXVar D u
    have hz_pos : 0 < z := mul_pos (by linarith [(charAShift_props k).1]) hx_pos
    have hf1 := pow_mul_exp_neg_le_fact 1 (by norm_num : (0 : ℝ) < 1 / 2) hz_pos.le
    have ha_le : charAShift k ≤ z / 10 := by dsimp only [z]; rw [le_div_iff₀ (by norm_num)]; nlinarith [(charAShift_props k).1]
    have h1 := hterm_norm 0 k
    simp only [polyaEPoly, abs_one, mul_one] at h1
    refine h1.trans ?_
    rw [hexp_half z]
    have h2 : charAShift k * Real.exp (-(1 / 2 : ℝ) * z) ≤ 1 / 5 := by
      have hf1' : z * Real.exp (-(1 / 2 : ℝ) * z) ≤ 2 := by simpa [Nat.factorial] using hf1
      calc charAShift k * Real.exp (-(1 / 2 : ℝ) * z)
          ≤ (z / 10) * Real.exp (-(1 / 2 : ℝ) * z) := mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le
        _ = (1 / 10) * (z * Real.exp (-(1 / 2 : ℝ) * z)) := by ring
        _ ≤ (1 / 10) * 2 := mul_le_mul_of_nonneg_left hf1' (by norm_num)
        _ = 1 / 5 := by norm_num
    rw [← mul_assoc]
    exact mul_le_mul h2 (hshift_exp k) (Real.exp_pos _).le (by norm_num)
  have hR1 : |charRSeries D χZ ε 1 u| ≤ 1 / 10 := by
    refine (hbound_series 1 2 (by norm_num) fun k => ?_).trans (by norm_num)
    set z := charAShift k * charXVar D u
    have hz_pos : 0 < z := mul_pos (by linarith [(charAShift_props k).1]) hx_pos
    have hf2 := pow_mul_exp_neg_le_fact 2 (by norm_num : (0 : ℝ) < 1 / 2) hz_pos.le
    have ha_le : charAShift k ≤ z / 10 := by dsimp only [z]; rw [le_div_iff₀ (by norm_num)]; nlinarith [(charAShift_props k).1]
    have h1 := hterm_norm 1 k
    simp only [polyaEPoly] at h1
    rw [abs_of_pos (by linarith : 0 < 2 * z)] at h1
    refine h1.trans ?_
    rw [hexp_half z]
    have h2 : charAShift k * (2 * z) * Real.exp (-(1 / 2 : ℝ) * z) ≤ 2 := by
      have hf2' : z ^ 2 * Real.exp (-(1 / 2 : ℝ) * z) ≤ 8 := by
        rw [neg_mul]; norm_num [Nat.factorial] at hf2; exact hf2
      calc charAShift k * (2 * z) * Real.exp (-(1 / 2 : ℝ) * z)
          ≤ (z / 10) * (2 * z) * Real.exp (-(1 / 2 : ℝ) * z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le (by linarith)) (Real.exp_pos _).le
        _ = (1 / 5) * (z ^ 2 * Real.exp (-(1 / 2 : ℝ) * z)) := by ring
        _ ≤ (1 / 5) * 8 := mul_le_mul_of_nonneg_left hf2' (by norm_num)
        _ ≤ 2 := by norm_num
    rw [← mul_assoc]
    exact mul_le_mul h2 (hshift_exp k) (Real.exp_pos _).le (by norm_num)
  have hR2 : |charRSeries D χZ ε 2 u| ≤ 1 / 10 := by
    refine (hbound_series 2 20 (by norm_num) fun k => ?_).trans (by norm_num)
    set z := charAShift k * charXVar D u
    have hz_ge1 : 1 ≤ z := by dsimp only [z]; nlinarith [(charAShift_props k).1]
    have hf3 := pow_mul_exp_neg_le_fact 3 (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 ≤ z)
    have ha_le : charAShift k ≤ z / 10 := by dsimp only [z]; rw [le_div_iff₀ (by norm_num)]; nlinarith [(charAShift_props k).1]
    have h1 := hterm_norm 2 k
    simp only [polyaEPoly] at h1
    have hE2 : |4 * z ^ 2 - 4 * z| ≤ 4 * z ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    refine (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE2 (by linarith [(charAShift_props k).1])) (Real.exp_pos _).le)).trans ?_
    rw [hexp_half z]
    have h2 : charAShift k * (4 * z ^ 2) * Real.exp (-(1 / 2 : ℝ) * z) ≤ 20 := by
      have hf3' : z ^ 3 * Real.exp (-(1 / 2 : ℝ) * z) ≤ 48 := by
        rw [neg_mul]; norm_num [Nat.factorial] at hf3; exact hf3
      calc charAShift k * (4 * z ^ 2) * Real.exp (-(1 / 2 : ℝ) * z)
          ≤ (z / 10) * (4 * z ^ 2) * Real.exp (-(1 / 2 : ℝ) * z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le (by positivity)) (Real.exp_pos _).le
        _ = (2 / 5) * (z ^ 3 * Real.exp (-(1 / 2 : ℝ) * z)) := by ring
        _ ≤ (2 / 5) * 48 := mul_le_mul_of_nonneg_left hf3' (by norm_num)
        _ ≤ 20 := by norm_num
    rw [← mul_assoc]
    exact mul_le_mul h2 (hshift_exp k) (Real.exp_pos _).le (by norm_num)
  exact ⟨hR0, hR1, hR2⟩

/-- **`GRH20` Master Theorem (Universal All-Conductor & All-Degree GORZ for ALL Real Dirichlet `L`-Functions):**
    For **EVERY** conductor `D ≥ 2`, **EVERY** real character lift `(χ, χZ)` with `χZ 1 = 1`,
    **EVERY** parity `ε ∈ {.even0, .odd1}`, and **EVERY** degree `d ≥ 1`:
    there exists `N₀ : ℕ` such that for ALL `n ≥ N₀`,
    `IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma D χZ ε) d n)`!
    (Works even when `Φ(0) < 0` on inert Heegner champions OR when `(log Φ)''(0) > 0` on `RH-GUARD-13` `d = -8`!) -/
theorem universal_real_dirichlet_all_deg_gorz {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (hχ1 : χZ 1 = 1) (ε : CharParity) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma D χZ ε) d n) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
  let Φ : ℝ → ℝ := charPolyaKernel D χZ ε
  let L : ℝ → ℝ := fun t => Real.log (Φ t)
  set u₀ : ℝ := (1 / 2 : ℝ) * Real.log (12 * (D : ℝ) / Real.pi)
  have hu₀_ge1 : 1 ≤ u₀ := by
    dsimp only [u₀]
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have he2 : Real.exp 2 < 75 / 10 := by
      have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have hgt : Real.exp 2 ≤ 12 * (D : ℝ) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos, Real.exp_pos 2]
    have hlog := Real.log_le_log (Real.exp_pos 2) hgt
    rw [Real.log_exp] at hlog; linarith
  have hx_u₀ : charXVar D u₀ = 12 := by
    unfold charXVar; dsimp only [u₀]
    rw [show 2 * ((1 / 2 : ℝ) * Real.log (12 * (D : ℝ) / Real.pi)) = Real.log (12 * (D : ℝ) / Real.pi) by ring,
      Real.exp_log (by positivity)]
    field_simp [hD_pos.ne', Real.pi_pos.ne']
  have hx_open : ∀ u : ℝ, u₀ - 1 / 20 < u → 10 ≤ charXVar D u := fun u hu => by
    unfold charXVar
    have h1 : Real.exp (2 * u₀) * Real.exp (-(1 / 10 : ℝ)) ≤ Real.exp (2 * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    have hmul : (Real.pi / (D : ℝ)) * Real.exp (2 * u₀) * (9 / 10 : ℝ) ≤
        (Real.pi / (D : ℝ)) * Real.exp (2 * u) := by
      have := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h1)
        (by positivity : 0 ≤ Real.pi / (D : ℝ))
      linarith
    unfold charXVar at hx_u₀; linarith
  have hx_tail : ∀ u : ℝ, u₀ ≤ u → 12 ≤ charXVar D u := fun u hu => by
    rw [← hx_u₀]; unfold charXVar
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  -- Continuity of `Φ` on `[0, u₀]` (does NOT require `Φ > 0` on `[0, u₀]`!)
  have hΦ_eq : ∀ u : ℝ, Φ u = charT0 D ε u * (1 + charRSeries D χZ ε 0 u) :=
    charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε
  have hT0_d : ∀ u : ℝ, HasDerivAt (charT0 D ε) (charT0 D ε u * (charAlpha ε - 2 * charXVar D u)) u := fun u => by
    unfold charT0
    have h1 : HasDerivAt (fun s => charAlpha ε * s) (charAlpha ε) u := by
      simpa using (hasDerivAt_id u).const_mul (charAlpha ε)
    have hx_d : HasDerivAt (charXVar D) (2 * charXVar D u) u := by
      unfold charXVar
      have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      exact (h2.exp.const_mul (Real.pi / (D : ℝ))).congr_deriv (by ring)
    exact ((h1.exp.const_mul 4).mul hx_d.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hΦ_d : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt Φ (charPhiDeriv D χZ ε u) u := fun u hu => by
    have heq : Φ = fun s => charT0 D ε s * (1 + charRSeries D χZ ε 0 s) := funext hΦ_eq
    rw [heq]
    exact ((hT0_d u).mul ((charRSeries_hasDerivAt hD2 hlift ε hu).1.const_add 1)).congr_deriv (by unfold charPhiDeriv; ring)
  have hcont_pre : ContinuousOn Φ (Set.Icc 0 u₀) :=
    continuousOn_of_forall_continuousAt fun u hu => (hΦ_d u (by linarith [hu.1])).continuousAt
  -- Open-tail positivity and exact `L'`, `L''` formulas on `(u₀ - 1/20, ∞)`
  have h1R_open : ∀ u : ℝ, u₀ - 1 / 20 < u → 1 / 2 ≤ 1 + charRSeries D χZ ε 0 u := fun u hu => by
    have h0 := (charRSeries_tail_bounds_of_x_ge_10 hD2 hlift ε (hx_open u hu)).1
    linarith [(abs_le.mp h0).1]
  have hpos_open : ∀ u : ℝ, u₀ - 1 / 20 < u → 0 < Φ u := fun u hu => by
    rw [hΦ_eq u]; exact mul_pos (by unfold charT0; positivity) (by linarith [h1R_open u hu])
  let D1 : ℝ → ℝ := fun t => charAlpha ε - 2 * charXVar D t + charRSeries D χZ ε 1 t / (1 + charRSeries D χZ ε 0 t)
  let D2 : ℝ → ℝ := fun t => -4 * charXVar D t +
    (charRSeries D χZ ε 2 t * (1 + charRSeries D χZ ε 0 t) - charRSeries D χZ ε 1 t ^ 2) /
      (1 + charRSeries D χZ ε 0 t) ^ 2
  have hL_d1_open : ∀ u : ℝ, u₀ - 1 / 20 < u → HasDerivAt L (D1 u) u := fun u hu => by
    have hu' : -(1 / 10 : ℝ) < u := by linarith
    have hT0p : 0 < charT0 D ε u := by unfold charT0; positivity
    have h1Rp : 0 < 1 + charRSeries D χZ ε 0 u := by linarith [h1R_open u hu]
    refine ((hΦ_d u hu').log (hpos_open u hu).ne').congr_deriv ?_
    rw [hΦ_eq u]; unfold charPhiDeriv; dsimp only [D1]; field_simp [hT0p.ne', h1Rp.ne']
  have hL_d2_open : ∀ u : ℝ, u₀ - 1 / 20 < u → HasDerivAt (deriv L) (D2 u) u := fun u hu => by
    have hu' : -(1 / 10 : ℝ) < u := by linarith
    have h1Rp : 0 < 1 + charRSeries D χZ ε 0 u := by linarith [h1R_open u hu]
    have ⟨hR1, hR2, _, _⟩ := charRSeries_hasDerivAt hD2 hlift ε hu'
    have hx_d : HasDerivAt (charXVar D) (2 * charXVar D u) u := by
      unfold charXVar
      have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      exact (h2.exp.const_mul (Real.pi / (D : ℝ))).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t => charAlpha ε - 2 * charXVar D t) (-4 * charXVar D u) u :=
      ((hx_d.const_mul 2).const_sub (charAlpha ε)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => charRSeries D χZ ε 1 t / (1 + charRSeries D χZ ε 0 t))
        ((charRSeries D χZ ε 2 u * (1 + charRSeries D χZ ε 0 u) - charRSeries D χZ ε 1 u ^ 2) /
          (1 + charRSeries D χZ ε 0 u) ^ 2) u :=
      (hR2.div (hR1.const_add 1) h1Rp.ne').congr_deriv (by ring)
    have heq : deriv L =ᶠ[𝓝 u] D1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun s hs => (hL_d1_open s hs).deriv
    exact (h1.add h2).congr_of_eventuallyEq heq
  -- Quantitative derivative bounds on `[u₀, ∞)`
  have hα_bd : 0 ≤ charAlpha ε ∧ charAlpha ε ≤ 3 / 2 := by cases ε <;> unfold charAlpha <;> norm_num
  have htail_est : ∀ u : ℝ, u₀ ≤ u →
      (3 / 2 : ℝ) * charXVar D u ≤ -deriv L u ∧ -deriv L u ≤ 3 * charXVar D u ∧
      3 * charXVar D u ≤ -iteratedDeriv 2 L u ∧ -iteratedDeriv 2 L u ≤ 5 * charXVar D u ∧
      |-deriv L u - (2 * charXVar D u - charAlpha ε)| ≤ 1 / 5 ∧
      |-iteratedDeriv 2 L u - 4 * charXVar D u| ≤ 1 := fun u hu => by
    have hu_o : u₀ - 1 / 20 < u := by linarith
    have hx12 : 12 ≤ charXVar D u := hx_tail u hu
    have ⟨hR0, hR1, hR2⟩ := charRSeries_tail_bounds_of_x_ge_10 hD2 hlift ε (u := u) (by linarith)
    have h1R_lo : 1 / 2 ≤ 1 + charRSeries D χZ ε 0 u := by linarith [(abs_le.mp hR0).1]
    have h1R_hi : 1 + charRSeries D χZ ε 0 u ≤ 3 / 2 := by linarith [(abs_le.mp hR0).2]
    have h1R_pos : 0 < 1 + charRSeries D χZ ε 0 u := by linarith
    have hq1 : |charRSeries D χZ ε 1 u / (1 + charRSeries D χZ ε 0 u)| ≤ 1 / 5 := by
      rw [abs_div, abs_of_pos h1R_pos, div_le_iff₀ h1R_pos]; linarith
    have hq2 : |(charRSeries D χZ ε 2 u * (1 + charRSeries D χZ ε 0 u) - charRSeries D χZ ε 1 u ^ 2) /
        (1 + charRSeries D χZ ε 0 u) ^ 2| ≤ 1 := by
      have hden_pos : 0 < (1 + charRSeries D χZ ε 0 u) ^ 2 := sq_pos_of_pos h1R_pos
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have hnum : |charRSeries D χZ ε 2 u * (1 + charRSeries D χZ ε 0 u) - charRSeries D χZ ε 1 u ^ 2| ≤ 1 / 5 := by
        have htri := abs_sub (charRSeries D χZ ε 2 u * (1 + charRSeries D χZ ε 0 u)) (charRSeries D χZ ε 1 u ^ 2)
        rw [abs_mul, abs_of_pos h1R_pos, abs_pow] at htri
        have hsq : |charRSeries D χZ ε 1 u| ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hR1 2
        nlinarith [abs_nonneg (charRSeries D χZ ε 2 u)]
      have hden_ge : (1 / 4 : ℝ) ≤ (1 + charRSeries D χZ ε 0 u) ^ 2 := by nlinarith
      linarith
    have hd1_eq : deriv L u = D1 u := (hL_d1_open u hu_o).deriv
    have hd2_eq : iteratedDeriv 2 L u = D2 u := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact (hL_d2_open u hu_o).deriv
    rw [hd1_eq, hd2_eq]; dsimp only [D1, D2]
    have hq1' := abs_le.mp hq1
    have hq2' := abs_le.mp hq2
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  have hseam_lo : (1 / 3 : ℝ) * (-iteratedDeriv 2 L u₀) ≤ -deriv L u₀ := by
    have h := htail_est u₀ le_rfl
    have h1 := (abs_le.mp h.2.2.2.2.1).1
    have h2 := (abs_le.mp h.2.2.2.2.2).2
    rw [hx_u₀] at h1 h2; linarith
  have hseam_hi : -deriv L u₀ ≤ (3 / 5 : ℝ) * (-iteratedDeriv 2 L u₀) := by
    have h := htail_est u₀ le_rfl
    have h1 := (abs_le.mp h.2.2.2.2.1).2
    have h2 := (abs_le.mp h.2.2.2.2.2).1
    rw [hx_u₀] at h1 h2; linarith
  have hres := tail_logConcave_expCurvature_kernel_gorz (Φ := Φ)
    (u₀ := u₀) (c_lo := 3 * Real.pi / (D : ℝ)) (C_1 := 3 * Real.pi / (D : ℝ)) (C_hi := 5 * Real.pi / (D : ℝ))
    hu₀_ge1 (by positivity) (by positivity) (by positivity)
    hcont_pre
    (fun u hu => hpos_open u (by linarith))
    (fun u hu => (hL_d1_open u (by linarith)).differentiableAt.hasDerivAt)
    (fun u hu => by
      have hd2 := hL_d2_open u (by linarith)
      have heq : iteratedDeriv 2 L u = D2 u := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact hd2.deriv
      rwa [heq])
    (fun u hu => by have := (htail_est u hu).1; have := hx_tail u hu; linarith)
    (fun u hu => by
      have h := (htail_est u hu).2.2.1; unfold charXVar at h
      calc 3 * Real.pi / (D : ℝ) * Real.exp (2 * u) = 3 * (Real.pi / (D : ℝ) * Real.exp (2 * u)) := by ring
        _ ≤ -iteratedDeriv 2 L u := h)
    (fun u hu => by
      have h := (htail_est u hu).2.1; unfold charXVar at h
      calc -deriv L u ≤ 3 * (Real.pi / (D : ℝ) * Real.exp (2 * u)) := h
        _ = 3 * Real.pi / (D : ℝ) * Real.exp (2 * u) := by ring)
    (fun u hu => by
      have h := (htail_est u hu).2.2.2.1; unfold charXVar at h
      calc -iteratedDeriv 2 L u ≤ 5 * (Real.pi / (D : ℝ) * Real.exp (2 * u)) := h
        _ = 5 * Real.pi / (D : ℝ) * Real.exp (2 * u) := by ring)
    hseam_lo hseam_hi d hd
  have hγ : (fun n : ℕ => ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) = charPolyaJensenGamma D χZ ε :=
    funext fun _ => rfl
  rwa [hγ] at hres

/-- **`GRH20` All-Odd-Prime Legendre Corollary:**
    For **EVERY** odd prime `p` (`p ≠ 2`), EVERY parity `ε`, and EVERY degree `d ≥ 1`, the Legendre
    character `χ_p = quadraticChar (ZMod p)` satisfies GORZ asymptotic Jensen hyperbolicity! -/
theorem all_odd_prime_legendre_char_all_deg_gorz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ε : CharParity) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly
        (jensenPoly (charPolyaJensenGamma p (fun m : ℤ => quadraticChar (ZMod p) (m : ZMod p)) ε) d n) := by
  have hp : p.Prime := Fact.out
  have hlift := (oddPrimeQuadCharC_primitive_and_lift p hp2).2.2.2.2
  have h1 : quadraticChar (ZMod p) ((1 : ℤ) : ZMod p) = 1 := by simp
  exact universal_real_dirichlet_all_deg_gorz hp.two_le hlift h1 ε d hd

/-- **`GRH20` Concrete Breakthrough Corollaries:**
    Instantiates `universal_real_dirichlet_all_deg_gorz` & `all_odd_prime_legendre_char_all_deg_gorz` on:
    1. **`d = -8` (`RH-GUARD-13`, non-log-concave at `u = 0`):** breaks `RH-GUARD-13` asymptotically
       for EVERY degree `d ≥ 1`!
    2. **Inert Heegner Champion #9 (`d = -163`, where `Θ_{-163}(1) < 0` and `Φ(0) < 0`)**!
    3. **Even Inert Champion (`d = +53`, `RH-GUARD-10b`, where `Θ_{+53}(1) < 0` and `Φ(0) < 0`)**!
    4. **Remaining `GRH7e` Turán Characters (`d = -3, +5, +8`)**! -/
theorem grh20_concrete_breakthrough_corollaries :
    letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    letI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
    letI : Fact (Nat.Prime 163) := ⟨by norm_num⟩
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 8 (fun m => ZMod.χ₈' (m : ZMod 8)) .odd1) d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 163 (fun m => quadraticChar (ZMod 163) (m : ZMod 163)) .odd1) d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 53 (fun m => quadraticChar (ZMod 53) (m : ZMod 53)) .even0) d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 3 (fun m => quadraticChar (ZMod 3) (m : ZMod 3)) .odd1) d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 5 (fun m => quadraticChar (ZMod 5) (m : ZMod 5)) .even0) d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 8 (fun m => ZMod.χ₈ (m : ZMod 8)) .even0) d n)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  have h8e := char4_char8_primitive_and_lifts.2.1.2.2.2
  have h8o := char4_char8_primitive_and_lifts.2.2.2.2.2
  refine ⟨fun d hd => universal_real_dirichlet_all_deg_gorz (by norm_num) h8o rfl .odd1 d hd,
    fun d hd => all_odd_prime_legendre_char_all_deg_gorz 163 (by norm_num) .odd1 d hd,
    fun d hd => all_odd_prime_legendre_char_all_deg_gorz 53 (by norm_num) .even0 d hd,
    fun d hd => all_odd_prime_legendre_char_all_deg_gorz 3 (by norm_num) .odd1 d hd,
    fun d hd => all_odd_prime_legendre_char_all_deg_gorz 5 (by norm_num) .even0 d hd,
    fun d hd => universal_real_dirichlet_all_deg_gorz (by norm_num) h8e rfl .even0 d hd⟩

end

#print axioms universal_real_dirichlet_all_deg_gorz
#print axioms all_odd_prime_legendre_char_all_deg_gorz
#print axioms grh20_concrete_breakthrough_corollaries

end ExactFlickerTheorem.RiemannHypothesis.Research.UniversalDirichletAllDegGORZTheorems
