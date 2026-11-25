module

public import RiemannHypothesis.Research.ParametricLogConcaveTuranEngine
public import RiemannHypothesis.Research.DirichletCharTuranEngine
public import RiemannHypothesis.Research.PolyaChebyshevMomentEngine
public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
public import RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirichletUniformTailAndDampedTuranEngine

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ParametricLogConcaveTuranEngine

@[expose] public section

/-!
# `GRH25.2b` — Universal Uniform Dirichlet Tail `L''' ≤ 0` & Infinite `cosh`-Damped Family

Formalizes:
1. `dirichlet_uniform_tail_logDeriv3_nonpos`: For **EVERY** conductor `D ≥ 2`, **EVERY** real
   character lift `|χZ| ≤ 1`, **BOTH** parities `.even0` and `.odd1`, and **EVERY** `u` with
   `2 ≤ charXVar D u` (`(1 / 2) * log (2 * D / π) ≤ u`), `1 + R_0(u) > 0`, `Φ(u) > 0`, and
   `iteratedDeriv 3 (log ∘ Φ) u ≤ 0` unconditionally (requiring NO prefix positivity hypothesis!).
2. `coshDamped_dirichlet_infinite_family_all_n_turan`: Once a real primitive character kernel
   (`1 + R_0 > 0` for `t > -1/10`) satisfies `(log Φ)'''(u) ≤ 16 * β₀ * u` on the compact prefix
   `[0, (1 / 2) * log (2 * D / π)]` (`β₀ ≥ 0`), EVERY `β ∈ [β₀, ∞)` satisfies global `L''' ≤ 0`
   on `(0, ∞)` and all-`n` degree-2 Turán hyperbolicity.
3. `dirichlet_all_n_turan_of_prefix_logDeriv3_nonpos`: the undamped `β₀ = β = 0` specialization.
-/

-- ============================================================================
-- SECTION 1: UNIVERSAL UNIFORM DIRICHLET TAIL `L''' ≤ 0` (`x_D(u) ≥ 2`)
-- ============================================================================

/-- Universal conductor-adaptive prefix upper endpoint `u_*(D) = (1 / 2) * log (2 * D / π)`
    where `charXVar D u = 2`. -/
noncomputable def dirichletPrefixEnd (D : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * (D : ℝ) / Real.pi)

/-- Exact 3rd derivative `(log (1 + R))'''(u)` for any real primitive character kernel. -/
noncomputable def charLog1RDeriv3 (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (u : ℝ) : ℝ :=
  let R := charRSeries D χZ ε 0 u; let R1 := charRSeries D χZ ε 1 u
  let R2 := charRSeries D χZ ε 2 u; let R3 := charRSeries D χZ ε 3 u
  R3 / (1 + R) - 3 * R2 * R1 / (1 + R) ^ 2 + 2 * R1 ^ 3 / (1 + R) ^ 3

theorem dirichletPrefixEnd_pos {D : ℕ} (hD2 : 2 ≤ D) : 0 < dirichletPrefixEnd D := by
  unfold dirichletPrefixEnd
  have hpi : Real.pi < 2 * (D : ℝ) := by
    have hD : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
    linarith [Real.pi_lt_four]
  have hgt : 1 < 2 * (D : ℝ) / Real.pi := (one_lt_div Real.pi_pos).mpr hpi
  exact mul_pos (by norm_num) (Real.log_pos hgt)

theorem charXVar_ge_two_iff {D : ℕ} (hD2 : 2 ≤ D) (u : ℝ) :
    2 ≤ charXVar D u ↔ dirichletPrefixEnd D ≤ u := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  unfold charXVar dirichletPrefixEnd
  rw [← div_le_iff₀' (by positivity : (0 : ℝ) < Real.pi / (D : ℝ))]
  have hdiv : 2 / (Real.pi / (D : ℝ)) = 2 * (D : ℝ) / Real.pi := by field_simp [hD_pos.ne']
  rw [hdiv, ← Real.log_le_iff_le_exp (by positivity : 0 < 2 * (D : ℝ) / Real.pi)]
  constructor <;> intro h <;> linarith

private theorem hasDerivAt_charXVar' (D : ℕ) (u : ℝ) :
    HasDerivAt (charXVar D) (2 * charXVar D u) u := by
  unfold charXVar
  refine (((hasDerivAt_id u).const_mul 2).exp.const_mul (Real.pi / (D : ℝ))).congr_deriv ?_
  simp only [id_eq]; ring

private theorem chiZ_one_eq_one {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) : χZ 1 = 1 := by
  have h := hlift.1 1
  simp only [Int.cast_one, map_one] at h
  simpa using h

private theorem exp_neg_one_le : Real.exp (-1) ≤ (10 / 27 : ℝ) := by
  have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h4
  have hge : (27 / 10 : ℝ) ≤ Real.exp 1 := by norm_num at h4; linarith
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)

private theorem exp_neg_three_le : Real.exp (-3) ≤ (1 / 19 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le 3
  rw [← Real.exp_natCast_mul] at h; norm_num at h; exact h.trans (by norm_num)

private theorem exp_neg_four_le : Real.exp (-4) ≤ (1 / 53 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le 4
  rw [← Real.exp_natCast_mul] at h; norm_num at h; exact h.trans (by norm_num)

private theorem exp_neg_six_le : Real.exp (-6) ≤ (1 / 387 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le 6
  rw [← Real.exp_natCast_mul] at h; norm_num at h; exact h.trans (by norm_num)

private theorem exp_neg_eight_le : Real.exp (-8) ≤ (1 / 2824 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le 8
  rw [← Real.exp_natCast_mul] at h; norm_num at h; exact h.trans (by norm_num)

private theorem polyaEPoly_abs_le_two_pow (j : ℕ) (hj : j ≤ 3) {z : ℝ} (hz : 3 ≤ z) :
    |polyaEPoly j z| ≤ (2 * z) ^ j := by
  rcases j with _ | _ | _ | _ | j'
  · simp [polyaEPoly]
  · simp [polyaEPoly, abs_of_nonneg (by linarith : 0 ≤ 2 * z)]
  · simp only [polyaEPoly]
    have hp : 0 ≤ 4 * z ^ 2 - 4 * z := by nlinarith
    rw [abs_of_nonneg hp, show (2 * z) ^ 2 = 4 * z ^ 2 by ring]; linarith
  · simp only [polyaEPoly]
    have hp : 0 ≤ 8 * z ^ 3 - 24 * z ^ 2 + 8 * z := by nlinarith [sq_nonneg (z - 2)]
    rw [abs_of_nonneg hp, show (2 * z) ^ 3 = 8 * z ^ 3 by ring]; nlinarith
  · exact absurd hj (by linarith)

private theorem charRTerm_abs_le_generic {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D}
    {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (ε : CharParity) (j k : ℕ) (hj : j ≤ 3)
    {u : ℝ} (hx : 1 ≤ charXVar D u) :
    |charRTerm D χZ ε j k u| ≤
      ((k + 2 : ℕ) : ℝ) * (2 * (charAShift k * charXVar D u)) ^ j *
        Real.exp (-(charAShift k * charXVar D u)) := by
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  have hχ_le : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast habs ((k + 2 : ℕ) : ℤ)
  have hw_le : |charWeight ε (k + 2)| ≤ ((k + 2 : ℕ) : ℝ) := by
    cases ε
    · unfold charWeight; rw [abs_one]; exact_mod_cast (show 1 ≤ k + 2 by linarith)
    · unfold charWeight; rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hz_ge3 : 3 ≤ charAShift k * charXVar D u := by
    have h1 := (charAShift_props k).1; nlinarith
  have hE := polyaEPoly_abs_le_two_pow j hj hz_ge3
  unfold charRTerm
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (Real.exp_pos _)]
  have hprod : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| *
      |polyaEPoly j (charAShift k * charXVar D u)| ≤
      ((k + 2 : ℕ) : ℝ) * (2 * (charAShift k * charXVar D u)) ^ j := by
    have h1 : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| ≤ ((k + 2 : ℕ) : ℝ) :=
      (mul_le_mul hχ_le hw_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    exact mul_le_mul h1 hE (abs_nonneg _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

private theorem tail_pow_exp_neg_le_fac (d : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z ^ d * Real.exp (-z) ≤ (Nat.factorial d : ℝ) := by
  have h := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp
    (Real.pow_div_factorial_le_exp z hz d)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos z)]; linarith

private theorem tsum_split_succ_abs_le {f : ℕ → ℝ} {b₀ B : ℝ}
    (hf : Summable (fun k => |f k|)) (hb₀ : |f 0| ≤ b₀) (hB : (∑' k : ℕ, |f (k + 1)|) ≤ B) :
    |∑' k : ℕ, f k| ≤ b₀ + B := by
  have hnm : Summable (fun k => ‖f k‖) := by simpa only [Real.norm_eq_abs] using hf
  have hle : |∑' k : ℕ, f k| ≤ ∑' k : ℕ, |f k| := by
    have h1 := norm_tsum_le_tsum_norm hnm
    simpa only [Real.norm_eq_abs] using h1
  calc |∑' k : ℕ, f k| ≤ ∑' k : ℕ, |f k| := hle
    _ = |f 0| + ∑' k : ℕ, |f (k + 1)| := hf.tsum_eq_zero_add
    _ ≤ b₀ + B := add_le_add hb₀ hB

private theorem charRSeries_x_ge_one_R0 {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D}
    {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (ε : CharParity)
    {u : ℝ} (hx : 1 ≤ charXVar D u) :
    |charRSeries D χZ ε 0 u| ≤ (1 / 5 : ℝ) := by
  have htail : ∀ k : ℕ, |charRTerm D χZ ε 0 (k + 1) u| ≤ 2 * (1 / 53 : ℝ) * (1 / 19 : ℝ) ^ k := fun k => by
    have h0 := charRTerm_abs_le_generic hD2 hlift ε 0 (k + 1) (by norm_num) hx
    rw [pow_zero, mul_one] at h0
    have hsh : 8 + 6 * (k : ℝ) ≤ charAShift (k + 1) := by
      unfold charAShift; push_cast; nlinarith
    have hk_le : ((k + 1 + 2 : ℕ) : ℝ) ≤ charAShift (k + 1) := (charAShift_props (k + 1)).2.2
    have hz_ge : 8 + 6 * (k : ℝ) ≤ charAShift (k + 1) * charXVar D u := by nlinarith
    set z : ℝ := charAShift (k + 1) * charXVar D u
    have hk_le_z : ((k + 1 + 2 : ℕ) : ℝ) ≤ z := hk_le.trans (by nlinarith [(charAShift_props (k + 1)).1])
    have hsplit : z * Real.exp (-z) = 2 * ((z / 2) ^ 1 * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by
      calc z * Real.exp (-z) = (2 * (z / 2)) * (Real.exp (-(z / 2)) * Real.exp (-(z / 2))) := by
            rw [show 2 * (z / 2) = z by ring, ← Real.exp_add, show -(z / 2) + -(z / 2) = -z by ring]
        _ = 2 * ((z / 2) ^ 1 * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by rw [pow_one]; ring
    have h1 := tail_pow_exp_neg_le_fac 1 (by linarith : 0 ≤ z / 2)
    simp only [Nat.factorial_one, Nat.cast_one] at h1
    have h2 : Real.exp (-(z / 2)) ≤ (1 / 53 : ℝ) * (1 / 19 : ℝ) ^ k := by
      have he : Real.exp (-(z / 2)) ≤ Real.exp (-(4 + 3 * (k : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have hid : Real.exp (-(4 + 3 * (k : ℝ))) = Real.exp (-4) * (Real.exp (-3)) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      rw [hid] at he
      exact he.trans (mul_le_mul exp_neg_four_le
        (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le k) (by positivity) (by positivity))
    calc |charRTerm D χZ ε 0 (k + 1) u| ≤ ((k + 1 + 2 : ℕ) : ℝ) * Real.exp (-z) := h0
      _ ≤ z * Real.exp (-z) := mul_le_mul_of_nonneg_right hk_le_z (Real.exp_pos _).le
      _ = 2 * ((z / 2) ^ 1 * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := hsplit
      _ ≤ 2 * 1 * ((1 / 53 : ℝ) * (1 / 19 : ℝ) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (Real.exp_pos _).le (by norm_num)
      _ = 2 * (1 / 53 : ℝ) * (1 / 19 : ℝ) ^ k := by ring
  have hgeo : Summable (fun k : ℕ => 2 * (1 / 53 : ℝ) * (1 / 19 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_tail : (∑' k : ℕ, |charRTerm D χZ ε 0 (k + 1) u|) ≤ 2 * (1 / 53 : ℝ) * (19 / 18 : ℝ) := by
    have hs := Summable.tsum_le_tsum htail
      (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) htail hgeo) hgeo
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs
    exact hs.trans_eq (by norm_num)
  have h0_le : |charRTerm D χZ ε 0 0 u| ≤ 2 * (1 / 19 : ℝ) := by
    have h0 := charRTerm_abs_le_generic hD2 hlift ε 0 0 (by norm_num) hx
    rw [pow_zero, mul_one] at h0
    have hz0 : 3 ≤ charAShift 0 * charXVar D u := by unfold charAShift; norm_num; linarith
    have h0' : |charRTerm D χZ ε 0 0 u| ≤ 2 * Real.exp (-(charAShift 0 * charXVar D u)) := by
      norm_num at h0 ⊢; exact h0
    calc |charRTerm D χZ ε 0 0 u| ≤ 2 * Real.exp (-(charAShift 0 * charXVar D u)) := h0'
      _ ≤ 2 * Real.exp (-3) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ 2 * (1 / 19 : ℝ) := mul_le_mul_of_nonneg_left exp_neg_three_le (by norm_num)
  have hsumm : Summable (fun k => |charRTerm D χZ ε 0 k u|) :=
    summable_nat_add_iff 1 |>.mp (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) htail hgeo)
  exact (tsum_split_succ_abs_le hsumm h0_le hsum_tail).trans (by norm_num)

private theorem charRSeries_tail_unif_bounds {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D}
    {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (ε : CharParity)
    {u : ℝ} (hx2 : 2 ≤ charXVar D u) :
    |charRSeries D χZ ε 0 u| ≤ (1 / 100 : ℝ) ∧
    |charRSeries D χZ ε 1 u| ≤ (1 / 10 : ℝ) ∧
    |charRSeries D χZ ε 2 u| ≤ (1 : ℝ) ∧
    |charRSeries D χZ ε 3 u| ≤ (10 : ℝ) := by
  have hx1 : 1 ≤ charXVar D u := by linarith
  have hgen : ∀ (j : ℕ) (hj : j ≤ 3),
      |charRSeries D χZ ε j u| ≤ 2 * 2 ^ j * (6 ^ j * (1 / 387 : ℝ)) +
        4 ^ j * (Nat.factorial (j + 1) : ℝ) * (1 / 2824 : ℝ) * (387 / 386 : ℝ) := fun j hj => by
    have h0_bd : |charRTerm D χZ ε j 0 u| ≤ 2 * 2 ^ j * (6 ^ j * (1 / 387 : ℝ)) := by
      have h0 := charRTerm_abs_le_generic hD2 hlift ε j 0 hj hx1
      have hz0 : 6 ≤ charAShift 0 * charXVar D u := by unfold charAShift; norm_num; linarith
      have hant := pow_mul_exp_neg_antitone j (by exact_mod_cast (show j ≤ 6 by linarith)) hz0
      calc |charRTerm D χZ ε j 0 u|
          ≤ ((0 + 2 : ℕ) : ℝ) * (2 * (charAShift 0 * charXVar D u)) ^ j *
              Real.exp (-(charAShift 0 * charXVar D u)) := h0
        _ = 2 * 2 ^ j * ((charAShift 0 * charXVar D u) ^ j *
              Real.exp (-(charAShift 0 * charXVar D u))) := by rw [mul_pow]; push_cast; ring
        _ ≤ 2 * 2 ^ j * ((6 : ℝ) ^ j * Real.exp (-6)) :=
            mul_le_mul_of_nonneg_left hant (by positivity)
        _ ≤ 2 * 2 ^ j * (6 ^ j * (1 / 387 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exp_neg_six_le (by positivity)) (by positivity)
    have htail : ∀ k : ℕ,
        |charRTerm D χZ ε j (k + 1) u| ≤
          (4 ^ j * (Nat.factorial (j + 1) : ℝ) * (1 / 2824 : ℝ)) * (1 / 387 : ℝ) ^ k := fun k => by
      have hk := charRTerm_abs_le_generic hD2 hlift ε j (k + 1) hj hx1
      have hsh : 8 + 6 * (k : ℝ) ≤ charAShift (k + 1) := by unfold charAShift; push_cast; nlinarith
      have hk_le : ((k + 1 + 2 : ℕ) : ℝ) ≤ charAShift (k + 1) := (charAShift_props (k + 1)).2.2
      set z : ℝ := charAShift (k + 1) * charXVar D u
      have hz_ge : 16 + 12 * (k : ℝ) ≤ z := by dsimp only [z]; nlinarith
      have hz_nn : 0 ≤ z := by linarith
      have hk_le_z2 : ((k + 1 + 2 : ℕ) : ℝ) ≤ z / 2 := by
        have h1 : charAShift (k + 1) ≤ z / 2 := by
          dsimp only [z]; nlinarith [(charAShift_props (k + 1)).1]
        exact hk_le.trans h1
      have hpow_fac := tail_pow_exp_neg_le_fac (j + 1) (by linarith : 0 ≤ z / 2)
      have hexp : Real.exp (-(z / 2)) ≤ (1 / 2824 : ℝ) * (1 / 387 : ℝ) ^ k := by
        have he : Real.exp (-(z / 2)) ≤ Real.exp (-(8 + 6 * (k : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        have hid : Real.exp (-(8 + 6 * (k : ℝ))) = Real.exp (-8) * (Real.exp (-6)) ^ k := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
        rw [hid] at he
        exact he.trans (mul_le_mul exp_neg_eight_le
          (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_six_le k) (by positivity) (by positivity))
      have halg : (z / 2) * (2 * z) ^ j * Real.exp (-z) =
          4 ^ j * ((z / 2) ^ (j + 1) * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by
        calc (z / 2) * (2 * z) ^ j * Real.exp (-z)
            = (z / 2) * (4 * (z / 2)) ^ j * (Real.exp (-(z / 2)) * Real.exp (-(z / 2))) := by
                rw [show (4 : ℝ) * (z / 2) = 2 * z by ring, ← Real.exp_add, show -(z / 2) + -(z / 2) = -z by ring]
          _ = 4 ^ j * ((z / 2) * (z / 2) ^ j * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by
                rw [mul_pow]; ring
          _ = 4 ^ j * ((z / 2) ^ (j + 1) * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by
                rw [pow_succ']
      calc |charRTerm D χZ ε j (k + 1) u|
          ≤ ((k + 1 + 2 : ℕ) : ℝ) * (2 * z) ^ j * Real.exp (-z) := hk
        _ ≤ (z / 2) * (2 * z) ^ j * Real.exp (-z) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hk_le_z2 (pow_nonneg (by linarith) j))
              (Real.exp_pos _).le
        _ = 4 ^ j * ((z / 2) ^ (j + 1) * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := halg
        _ ≤ 4 ^ j * (Nat.factorial (j + 1) : ℝ) * ((1 / 2824 : ℝ) * (1 / 387 : ℝ) ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_fac (by positivity)) hexp (Real.exp_pos _).le (by positivity)
        _ = (4 ^ j * (Nat.factorial (j + 1) : ℝ) * (1 / 2824 : ℝ)) * (1 / 387 : ℝ) ^ k := by ring
    have hgeo : Summable (fun k : ℕ =>
        (4 ^ j * (Nat.factorial (j + 1) : ℝ) * (1 / 2824 : ℝ)) * (1 / 387 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_tail : (∑' k : ℕ, |charRTerm D χZ ε j (k + 1) u|) ≤
        4 ^ j * (Nat.factorial (j + 1) : ℝ) * (1 / 2824 : ℝ) * (387 / 386 : ℝ) := by
      have hs := Summable.tsum_le_tsum htail
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) htail hgeo) hgeo
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs
      exact hs.trans_eq (by norm_num [mul_assoc])
    have hsumm : Summable (fun k => |charRTerm D χZ ε j k u|) :=
      summable_nat_add_iff 1 |>.mp (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) htail hgeo)
    exact tsum_split_succ_abs_le hsumm h0_bd hsum_tail
  refine ⟨(hgen 0 (by norm_num)).trans (by norm_num [Nat.factorial]),
    (hgen 1 (by norm_num)).trans (by norm_num [Nat.factorial]),
    (hgen 2 (by norm_num)).trans (by norm_num [Nat.factorial]),
    (hgen 3 (by norm_num)).trans (by norm_num [Nat.factorial])⟩

private theorem charLogDeriv3_tail_eq_of_local_pos {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {ε : CharParity}
    (hlift : IsRealCharLift D χ χZ)
    {u_lo : ℝ} (hu_lo : -(1 / 10 : ℝ) < u_lo)
    (h1R_pos : ∀ t : ℝ, u_lo < t → 0 < 1 + charRSeries D χZ ε 0 t)
    {u : ℝ} (hu : u_lo < u) :
    0 < charPolyaKernel D χZ ε u ∧
    iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u =
      -8 * charXVar D u + charLog1RDeriv3 D χZ ε u := by
  have hχ1 : χZ 1 = 1 := chiZ_one_eq_one hlift
  let L : ℝ → ℝ := fun t => Real.log (charPolyaKernel D χZ ε t)
  let L1d1 : ℝ → ℝ := fun t => charAlpha ε - 2 * charXVar D t
  let L1d2 : ℝ → ℝ := fun t => -4 * charXVar D t
  let L1d3 : ℝ → ℝ := fun t => -8 * charXVar D t
  let D1 : ℝ → ℝ := fun t => charRSeries D χZ ε 1 t / (1 + charRSeries D χZ ε 0 t)
  let D2 : ℝ → ℝ := fun t =>
    (charRSeries D χZ ε 2 t * (1 + charRSeries D χZ ε 0 t) - charRSeries D χZ ε 1 t ^ 2) /
      (1 + charRSeries D χZ ε 0 t) ^ 2
  let D3 : ℝ → ℝ := fun t => charLog1RDeriv3 D χZ ε t
  have hPhi_pos : ∀ t : ℝ, u_lo < t → 0 < charPolyaKernel D χZ ε t := fun t ht => by
    rw [charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε t]
    exact mul_pos (by unfold charT0; positivity) (h1R_pos t ht)
  have hT0_d : ∀ t : ℝ, HasDerivAt (charT0 D ε) (charT0 D ε t * (charAlpha ε - 2 * charXVar D t)) t := fun t => by
    unfold charT0
    have h1 : HasDerivAt (fun s => charAlpha ε * s) (charAlpha ε) t := by
      simpa using (hasDerivAt_id t).const_mul (charAlpha ε)
    have h2 := (h1.exp.const_mul 4).mul (hasDerivAt_charXVar' D t).neg.exp
    refine h2.congr_deriv ?_; simp only [Pi.neg_apply]; ring
  have hPhi_d : ∀ t, u_lo < t → HasDerivAt (charPolyaKernel D χZ ε) (charPhiDeriv D χZ ε t) t := fun t ht => by
    have ht10 : -(1 / 10 : ℝ) < t := by linarith
    have heq : charPolyaKernel D χZ ε = fun s => charT0 D ε s * (1 + charRSeries D χZ ε 0 s) :=
      funext (charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε)
    rw [heq]
    refine ((hT0_d t).mul ((charRSeries_hasDerivAt hD2 hlift ε ht10).1.const_add 1)).congr_deriv ?_
    unfold charPhiDeriv; ring
  have hL_d1 : ∀ t, u_lo < t → HasDerivAt L (L1d1 t + D1 t) t := fun t ht => by
    have hT0_pos : 0 < charT0 D ε t := by unfold charT0; positivity
    refine ((hPhi_d t ht).log (hPhi_pos t ht).ne').congr_deriv ?_
    rw [charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε t]
    unfold charPhiDeriv; dsimp only [L1d1, D1]; field_simp [hT0_pos.ne', (h1R_pos t ht).ne']
  have hL_d2 : ∀ t, u_lo < t → HasDerivAt (deriv L) (L1d2 t + D2 t) t := fun t ht => by
    have ht10 : -(1 / 10 : ℝ) < t := by linarith
    have ⟨hR1, hR2, _, _⟩ := charRSeries_hasDerivAt hD2 hlift ε ht10
    have h1 : HasDerivAt L1d1 (L1d2 t) t :=
      (((hasDerivAt_charXVar' D t).const_mul 2).const_sub (charAlpha ε)).congr_deriv (by dsimp only [L1d2]; ring)
    have h2 : HasDerivAt D1 (D2 t) t :=
      (hR2.div (hR1.const_add 1) (h1R_pos t ht).ne').congr_deriv (by dsimp only [D2]; ring)
    have heq : deriv L =ᶠ[𝓝 t] fun s => L1d1 s + D1 s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hL_d1 s hs).deriv
    exact (h1.add h2).congr_of_eventuallyEq heq
  have hL_d3 : ∀ t, u_lo < t → HasDerivAt (fun s => L1d2 s + D2 s) (L1d3 t + D3 t) t := fun t ht => by
    have ht10 : -(1 / 10 : ℝ) < t := by linarith
    have h1R := h1R_pos t ht
    have ⟨hR1, hR2, hR3, _⟩ := charRSeries_hasDerivAt hD2 hlift ε ht10
    have h1 : HasDerivAt L1d2 (L1d3 t) t :=
      ((hasDerivAt_charXVar' D t).const_mul (-4)).congr_deriv (by dsimp only [L1d3]; ring)
    have hnum := (hR3.mul (hR1.const_add 1)).sub (hR2.pow 2)
    have hden := (hR1.const_add 1).pow 2
    have h2 : HasDerivAt D2 (D3 t) t := by
      refine (hnum.div hden (pow_ne_zero 2 h1R.ne')).congr_deriv ?_
      dsimp only [D3]; unfold charLog1RDeriv3
      simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp [h1R.ne']; ring
    exact h1.add h2
  have hd2_eq : iteratedDeriv 2 L =ᶠ[𝓝 u] fun s => L1d2 s + D2 s := by
    filter_upwards [Ioi_mem_nhds hu] with s hs
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact (hL_d2 s hs).deriv
  refine ⟨hPhi_pos u hu, ?_⟩
  rw [iteratedDeriv_succ, hd2_eq.deriv_eq]
  exact (hL_d3 u hu).deriv

/-- **Universal Uniform Dirichlet Tail `L''' ≤ 0` Theorem:**
    For **EVERY** conductor `D ≥ 2`, **EVERY** real character lift `|χZ| ≤ 1`,
    **BOTH** parities `.even0` and `.odd1`, and **EVERY** `u` with `2 ≤ charXVar D u`
    (`(1 / 2) * log (2 * D / π) ≤ u`), the exact perturbation `1 + R_0(u) > 0`, `Φ(u) > 0`, and
    `iteratedDeriv 3 (log ∘ Φ) u ≤ 0` unconditionally (no global positivity hypothesis needed). -/
theorem dirichlet_uniform_tail_logDeriv3_nonpos
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) (ε : CharParity)
    {u : ℝ} (hx2 : 2 ≤ charXVar D u) :
    0 < 1 + charRSeries D χZ ε 0 u ∧
    0 < charPolyaKernel D χZ ε u ∧
    iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u =
      -8 * charXVar D u + charLog1RDeriv3 D χZ ε u ∧
    iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u ≤ 0 := by
  have hu_ge : dirichletPrefixEnd D ≤ u := (charXVar_ge_two_iff hD2 u).mp hx2
  let u_lo : ℝ := dirichletPrefixEnd D - (1 / 20 : ℝ)
  have hu_lo_10 : -(1 / 10 : ℝ) < u_lo := by
    dsimp only [u_lo]; linarith [dirichletPrefixEnd_pos hD2]
  have hu_gt : u_lo < u := by dsimp only [u_lo]; linarith
  have h1R_local : ∀ t : ℝ, u_lo < t → 0 < 1 + charRSeries D χZ ε 0 t := fun t ht => by
    have hx_t : 1 ≤ charXVar D t := by
      have h2t : charXVar D (dirichletPrefixEnd D) = 2 := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
        unfold charXVar dirichletPrefixEnd
        rw [show 2 * ((1 / 2 : ℝ) * Real.log (2 * (D : ℝ) / Real.pi)) = Real.log (2 * (D : ℝ) / Real.pi) by ring,
          Real.exp_log (by positivity : 0 < 2 * (D : ℝ) / Real.pi)]
        field_simp [hD_pos.ne']
      have hexp : (9 / 10 : ℝ) ≤ Real.exp (2 * (t - dirichletPrefixEnd D)) := by
        linarith [Real.add_one_le_exp (2 * (t - dirichletPrefixEnd D)),
          show (-(1 / 20 : ℝ)) < t - dirichletPrefixEnd D by dsimp only [u_lo] at ht; linarith]
      have hfac : charXVar D t = charXVar D (dirichletPrefixEnd D) * Real.exp (2 * (t - dirichletPrefixEnd D)) := by
        unfold charXVar; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hfac, h2t]; nlinarith
    have hR0 := abs_le.mp (charRSeries_x_ge_one_R0 hD2 hlift ε hx_t)
    linarith
  have hch := charLogDeriv3_tail_eq_of_local_pos hD2 hlift hu_lo_10 h1R_local hu_gt
  have hbd := charRSeries_tail_unif_bounds hD2 hlift ε hx2
  have hR0_pos : 0 < 1 + charRSeries D χZ ε 0 u := by linarith [(abs_le.mp hbd.1).1]
  have hD3_le : |charLog1RDeriv3 D χZ ε u| ≤ (12 : ℝ) := by
    let R := charRSeries D χZ ε 0 u; let R1 := charRSeries D χZ ε 1 u
    let R2 := charRSeries D χZ ε 2 u; let R3 := charRSeries D χZ ε 3 u
    have hden : (99 / 100 : ℝ) ≤ 1 + R := by linarith [(abs_le.mp hbd.1).1]
    have ht1 : |R3 / (1 + R)| ≤ (10 : ℝ) / (99 / 100 : ℝ) := by
      rw [abs_div, abs_of_pos hR0_pos]
      exact div_le_div₀ (by norm_num) hbd.2.2.2 (by norm_num) hden
    have ht2 : |3 * R2 * R1 / (1 + R) ^ 2| ≤ (3 * 1 * (1 / 10 : ℝ)) / (99 / 100 : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hR0_pos), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hnum : 3 * |R2| * |R1| ≤ 3 * 1 * (1 / 10 : ℝ) := by
        nlinarith [hbd.2.1, hbd.2.2.1, abs_nonneg R1, abs_nonneg R2]
      exact div_le_div₀ (by norm_num) hnum (by norm_num) (pow_le_pow_left₀ (by norm_num) hden 2)
    have ht3 : |2 * R1 ^ 3 / (1 + R) ^ 3| ≤ (2 * (1 / 10 : ℝ) ^ 3) / (99 / 100 : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hR0_pos 3), abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hnum : 2 * |R1| ^ 3 ≤ 2 * (1 / 10 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbd.2.1 3) (by norm_num)
      exact div_le_div₀ (by norm_num) hnum (by norm_num) (pow_le_pow_left₀ (by norm_num) hden 3)
    unfold charLog1RDeriv3
    have hab1 := abs_add_le (R3 / (1 + R) - 3 * R2 * R1 / (1 + R) ^ 2) (2 * R1 ^ 3 / (1 + R) ^ 3)
    have hab2 := abs_sub (R3 / (1 + R)) (3 * R2 * R1 / (1 + R) ^ 2)
    have hnum_bd : (10 : ℝ) / (99 / 100 : ℝ) + (3 * 1 * (1 / 10 : ℝ)) / (99 / 100 : ℝ) ^ 2 +
        (2 * (1 / 10 : ℝ) ^ 3) / (99 / 100 : ℝ) ^ 3 ≤ 12 := by norm_num
    linarith
  have hL3_le : iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u ≤ 0 := by
    rw [hch.2]
    linarith [(abs_le.mp hD3_le).2, hx2]
  exact ⟨hR0_pos, hch.1, hch.2, hL3_le⟩

-- ============================================================================
-- SECTION 2: INFINITE `cosh`-DAMPED DIRICHLET FAMILY (`∀ β ≥ β₀`)
-- ============================================================================

/-- `cosh`-damped character kernel `exp (-β * (cosh (2 * u) - 1)) * charPolyaKernel D χZ ε u`. -/
noncomputable def coshDampedCharKernel (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (β u : ℝ) : ℝ :=
  Real.exp (-β * (Real.cosh (2 * u) - 1)) * charPolyaKernel D χZ ε u

private theorem charRSeries_global_bounded {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D}
    {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (ε : CharParity) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u → |charRSeries D χZ ε 0 u| ≤ B ∧ |charRSeries D χZ ε 1 u| ≤ B := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  let c0 : ℝ := Real.pi / (D : ℝ)
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  let M_bd : ℝ := (1 / (c0 / 4)) * Real.exp (-(c0 / 4) * 3) * (1 / (1 - Real.exp (-c0)))
  have hM_nn : 0 ≤ M_bd := by
    dsimp only [M_bd]
    have hlt : Real.exp (-c0) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsub : 0 < 1 - Real.exp (-c0) := by linarith
    positivity
  have hx_lo : ∀ u : ℝ, 0 ≤ u → c0 ≤ charXVar D u := fun u hu => by
    unfold charXVar; dsimp only [c0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * u)) hc0_pos.le
  have hterm : ∀ j : ℕ, j ≤ 1 → ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u →
      |charRTerm D χZ ε j k u| ≤ (4 / (c0 / 4)) * Real.exp (-(c0 / 4) * (3 + 4 * (k : ℝ))) := fun j hj k u hu => by
    have habs := (isRealCharLift_props hD2 hlift).2.2.1
    have hχ_le : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast habs ((k + 2 : ℕ) : ℤ)
    have hw_le : |charWeight ε (k + 2)| ≤ ((k + 2 : ℕ) : ℝ) := by
      cases ε
      · unfold charWeight; rw [abs_one]; exact_mod_cast (show 1 ≤ k + 2 by linarith)
      · unfold charWeight; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hk_le : ((k + 2 : ℕ) : ℝ) ≤ charAShift k := (charAShift_props k).2.2
    have ha_ge : 3 + 4 * (k : ℝ) ≤ charAShift k := (charAShift_props k).2.1
    set z : ℝ := charAShift k * charXVar D u
    have hz_ge : c0 * (3 + 4 * (k : ℝ)) ≤ z := by
      dsimp only [z]; rw [mul_comm c0]
      exact mul_le_mul ha_ge (hx_lo u hu) hc0_pos.le (by linarith [(charAShift_props k).1])
    have hz_nn : 0 ≤ z := by
      have hc0_prod : 0 ≤ c0 * (3 + 4 * (k : ℝ)) := by positivity
      linarith
    have hE_le : |polyaEPoly j z| * Real.exp (-z) ≤ 4 * Real.exp (-(z / 2)) := by
      rcases hj.lt_or_eq with hj0 | rfl
      · have hjz : j = 0 := Nat.lt_one_iff.mp hj0; subst hjz
        simp only [polyaEPoly, abs_one, one_mul]
        exact (Real.exp_le_exp.mpr (by linarith : -z ≤ -(z / 2))).trans (by linarith [Real.exp_pos (-(z / 2))])
      · simp only [polyaEPoly, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hz_nn]
        have h1 := tail_pow_exp_neg_le_fac 1 (by linarith : 0 ≤ z / 2)
        simp only [Nat.factorial_one, Nat.cast_one, pow_one] at h1
        have halg : 2 * z * Real.exp (-z) = 4 * ((z / 2) * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by
          calc 2 * z * Real.exp (-z)
              = 4 * (z / 2) * (Real.exp (-(z / 2)) * Real.exp (-(z / 2))) := by
                  rw [← Real.exp_add, show -(z / 2) + -(z / 2) = -z by ring]; ring
            _ = 4 * ((z / 2) * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by ring
        rw [halg]
        calc 4 * ((z / 2) * Real.exp (-(z / 2))) * Real.exp (-(z / 2))
            ≤ 4 * 1 * Real.exp (-(z / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.exp_pos _).le
          _ = 4 * Real.exp (-(z / 2)) := by ring
    have ha_exp : charAShift k * Real.exp (-(z / 2)) ≤
        (1 / (c0 / 4)) * Real.exp (-(c0 / 4) * (3 + 4 * (k : ℝ))) := by
      have ha_nn : 0 ≤ charAShift k := by linarith [(charAShift_props k).1]
      have h1 := tail_pow_exp_neg_le_fac 1 (by positivity : 0 ≤ (c0 / 4) * charAShift k)
      simp only [Nat.factorial_one, Nat.cast_one, pow_one] at h1
      have h1' : (c0 / 4) * charAShift k * Real.exp (-(c0 / 4) * charAShift k) ≤ 1 := by
        simpa only [show -(c0 / 4) * charAShift k = -(c0 / 4 * charAShift k) by ring] using h1
      have h2 : Real.exp (-(z / 2)) ≤ Real.exp (-(c0 / 4) * charAShift k) * Real.exp (-(c0 / 4) * charAShift k) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        dsimp only [z]; nlinarith [hx_lo u hu, ha_nn]
      have h3 : Real.exp (-(c0 / 4) * charAShift k) ≤ Real.exp (-(c0 / 4) * (3 + 4 * (k : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmul2 : charAShift k * Real.exp (-(z / 2)) ≤
          (1 / (c0 / 4)) * ((c0 / 4) * charAShift k * Real.exp (-(c0 / 4) * charAShift k)) *
            Real.exp (-(c0 / 4) * charAShift k) := by
        have hstep := mul_le_mul_of_nonneg_left h2 ha_nn
        refine hstep.trans_eq ?_; field_simp [hc0_pos.ne']
      calc charAShift k * Real.exp (-(z / 2))
          ≤ (1 / (c0 / 4)) * ((c0 / 4) * charAShift k * Real.exp (-(c0 / 4) * charAShift k)) *
              Real.exp (-(c0 / 4) * charAShift k) := hmul2
        _ ≤ (1 / (c0 / 4)) * 1 * Real.exp (-(c0 / 4) * (3 + 4 * (k : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1' (by positivity)) h3 (Real.exp_pos _).le (by positivity)
        _ = (1 / (c0 / 4)) * Real.exp (-(c0 / 4) * (3 + 4 * (k : ℝ))) := by ring
    unfold charRTerm
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (Real.exp_pos _)]
    have hcw : |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| ≤ charAShift k :=
      ((mul_le_mul hχ_le hw_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])).trans hk_le
    calc |(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)| * |polyaEPoly j z| * Real.exp (-z)
        = (|(χZ ((k + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (k + 2)|) * (|polyaEPoly j z| * Real.exp (-z)) := by ring
      _ ≤ charAShift k * (4 * Real.exp (-(z / 2))) :=
          mul_le_mul hcw hE_le (by positivity) (by linarith [(charAShift_props k).1])
      _ = 4 * (charAShift k * Real.exp (-(z / 2))) := by ring
      _ ≤ 4 * ((1 / (c0 / 4)) * Real.exp (-(c0 / 4) * (3 + 4 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left ha_exp (by norm_num)
      _ = (4 / (c0 / 4)) * Real.exp (-(c0 / 4) * (3 + 4 * (k : ℝ))) := by ring
  let C_g : ℝ := (4 / (c0 / 4)) * Real.exp (-(c0 / 4) * 3)
  have hgeo_bd : ∀ k : ℕ, (4 / (c0 / 4)) * Real.exp (-(c0 / 4) * (3 + 4 * (k : ℝ))) =
      C_g * (Real.exp (-c0)) ^ k := fun k => by
    dsimp only [C_g]; rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hgeo : Summable (fun k : ℕ => C_g * (Real.exp (-c0)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C_g
  refine ⟨4 * M_bd, by linarith, fun u hu => ?_⟩
  have hbd_j : ∀ j : ℕ, j ≤ 1 → |charRSeries D χZ ε j u| ≤ 4 * M_bd := fun j hj => by
    have hle : ∀ k : ℕ, |charRTerm D χZ ε j k u| ≤ C_g * (Real.exp (-c0)) ^ k := fun k =>
      (hterm j hj k u hu).trans_eq (hgeo_bd k)
    have hs : Summable (fun k : ℕ => |charRTerm D χZ ε j k u|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hgeo
    have hnm : Summable (fun k : ℕ => ‖charRTerm D χZ ε j k u‖) := by
      simpa only [Real.norm_eq_abs] using hs
    have hts : |charRSeries D χZ ε j u| ≤ ∑' k : ℕ, |charRTerm D χZ ε j k u| := by
      unfold charRSeries
      have h1 := norm_tsum_le_tsum_norm hnm
      simpa only [Real.norm_eq_abs] using h1
    calc |charRSeries D χZ ε j u| ≤ ∑' k : ℕ, |charRTerm D χZ ε j k u| := hts
      _ ≤ ∑' k : ℕ, C_g * (Real.exp (-c0)) ^ k := Summable.tsum_le_tsum hle hs hgeo
      _ = 4 * M_bd := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))]
          dsimp only [C_g, M_bd]; ring
  exact ⟨hbd_j 0 (by norm_num), hbd_j 1 (by norm_num)⟩

private theorem charPhiDeriv_continuousOn {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D}
    {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) (ε : CharParity) :
    ContinuousOn (charPhiDeriv D χZ ε) (Set.Ioi 0) := by
  unfold charPhiDeriv
  have hT0 : Continuous (charT0 D ε) := by unfold charT0 charXVar; fun_prop
  have hX : Continuous (charXVar D) := by unfold charXVar; fun_prop
  have hR0 : ContinuousOn (charRSeries D χZ ε 0) (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun u hu =>
      (charRSeries_hasDerivAt hD2 hlift ε (by linarith [Set.mem_Ioi.mp hu])).1.continuousAt
  have hR1 : ContinuousOn (charRSeries D χZ ε 1) (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun u hu =>
      (charRSeries_hasDerivAt hD2 hlift ε (by linarith [Set.mem_Ioi.mp hu])).2.1.continuousAt
  exact hT0.continuousOn.mul
    (((continuousOn_const.sub (continuousOn_const.mul hX.continuousOn)).mul (continuousOn_const.add hR0)).add hR1)

/-- **Infinite `cosh`-Damped Dirichlet Family All-`n` Turán Hyperbolicity Theorem:**
    For ANY primitive real Dirichlet character `(D, χ, χZ, ε)` (`rootNumber = 1`) with
    `1 + R_0(t) > 0` for `t > -1/10`, once its compact prefix `[0, (1/2) * log (2*D/π)]` satisfies
    `(log Φ)'''(u) ≤ 16 * β₀ * u` (`β₀ ≥ 0`), EVERY `β ∈ [β₀, ∞)` yields `(log Φ_β)''' ≤ 0` globally
    on `(0, ∞)` and hence all-`n` degree-2 Turán hyperbolicity! -/
theorem coshDamped_dirichlet_infinite_family_all_n_turan
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {ε : CharParity}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (hpar : (ε = .even0 ∧ χ.Even) ∨ (ε = .odd1 ∧ χ.Odd))
    (h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries D χZ ε 0 t)
    {β₀ β : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : β₀ ≤ β)
    (hprefix : ∀ u ∈ Set.Icc (0 : ℝ) (dirichletPrefixEnd D),
      iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u ≤ 16 * β₀ * u) (n : ℕ) :
    let Φ := coshDampedCharKernel D χZ ε β
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hχ1 : χZ 1 = 1 := chiZ_one_eq_one hlift
  have hfull := hasDerivAt_log_charPolyaKernel_chain hD2 hprim hinv hroot hlift hpar hχ1 h1R_pos
  have hchain := hfull.1
  let L_c : ℝ → ℝ := fun t => Real.log (charPolyaKernel D χZ ε t)
  let cPhi : ℝ → ℝ := charPolyaKernel D χZ ε
  let cPhi' : ℝ → ℝ := charPhiDeriv D χZ ε
  let e_b : ℝ → ℝ := fun t => Real.exp (-β * (Real.cosh (2 * t) - 1))
  let e_b' : ℝ → ℝ := fun t => (-2 * β * Real.sinh (2 * t)) * e_b t
  let Φ : ℝ → ℝ := coshDampedCharKernel D χZ ε β
  let Φ' : ℝ → ℝ := fun t => e_b t * cPhi' t + e_b' t * cPhi t
  let L2 : ℝ → ℝ := fun t => -4 * β * Real.cosh (2 * t) + iteratedDeriv 2 L_c t
  let L3 : ℝ → ℝ := fun t => -8 * β * Real.sinh (2 * t) + iteratedDeriv 3 L_c t
  have he_b_pos : ∀ t : ℝ, 0 < e_b t := fun t => Real.exp_pos _
  have hcPhi_pos : ∀ t : ℝ, 0 ≤ t → 0 < cPhi t := fun t ht => (hchain t (by linarith)).1
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < Φ t := fun t ht =>
    mul_pos (he_b_pos t) (hcPhi_pos t (Set.mem_Ioi.mp ht).le)
  have he_b_d : ∀ t : ℝ, HasDerivAt e_b (e_b' t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.cosh (2 * s) - 1) (2 * Real.sinh (2 * t)) t :=
      (((Real.hasDerivAt_cosh (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2)).sub_const 1).congr_deriv
        (by ring)
    exact (h1.const_mul (-β)).exp.congr_deriv (by dsimp only [e_b', e_b]; ring)
  have hΦ_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt Φ (Φ' t) t := fun t ht =>
    ((he_b_d t).mul (hchain t (by linarith)).2.1).congr_deriv (by dsimp only [Φ']; ring)
  have hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0 := (hΦ_d 0 le_rfl).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u := fun u hu => hΦ_d u (Set.mem_Ioi.mp hu).le
  have hΦ'_0 : Φ' 0 = 0 := by
    have hL1_0 := hfull.2.1
    have hPhi_0_d := (hchain 0 (by norm_num)).2.1
    have hL1_eq0 : cPhi' 0 / cPhi 0 = deriv L_c 0 := by
      have hd := (hPhi_0_d.log (hcPhi_pos 0 le_rfl).ne').deriv
      simpa only [L_c, cPhi', cPhi] using hd.symm
    have hcPhi'_0 : cPhi' 0 = 0 := by
      rw [hL1_0] at hL1_eq0
      exact (div_eq_zero_iff.mp hL1_eq0).resolve_right (hcPhi_pos 0 le_rfl).ne'
    dsimp only [Φ', e_b']
    simp only [hcPhi'_0, mul_zero, Real.sinh_zero, zero_mul, add_zero]
  have hlog_eq : ∀ t : ℝ, 0 ≤ t → Φ' t / Φ t = -2 * β * Real.sinh (2 * t) + deriv L_c t := fun t ht => by
    have hc_ne : cPhi t ≠ 0 := (hcPhi_pos t ht).ne'
    have he_ne : e_b t ≠ 0 := (he_b_pos t).ne'
    have hL_d : deriv L_c t = cPhi' t / cPhi t := ((hchain t (by linarith)).2.1.log hc_ne).deriv
    have hΦ_eq : Φ t = e_b t * cPhi t := rfl
    have hΦ'_eq : Φ' t = e_b t * cPhi' t + (-2 * β * Real.sinh (2 * t)) * e_b t * cPhi t := by
      dsimp only [Φ', e_b']
    rw [hL_d, hΦ_eq, hΦ'_eq]; field_simp [he_ne, hc_ne]; ring
  have hL1_cont0 : ContinuousWithinAt (fun t : ℝ => Φ' t / Φ t) (Set.Ici 0) 0 := by
    have hcont_sinh : Continuous (fun t : ℝ => -2 * β * Real.sinh (2 * t)) := by fun_prop
    have hcont_L1 : ContinuousAt (fun t : ℝ => -2 * β * Real.sinh (2 * t) + deriv L_c t) 0 :=
      hcont_sinh.continuousAt.add (hchain 0 (by norm_num)).2.2.2.1.continuousAt
    exact hcont_L1.continuousWithinAt.congr (fun t ht => hlog_eq t ht) (hlog_eq 0 le_rfl)
  have hderiv2 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => Φ' t / Φ t) (L2 u) u := fun u hu => by
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hs : HasDerivAt (fun t : ℝ => -2 * β * Real.sinh (2 * t)) (-4 * β * Real.cosh (2 * u)) u :=
      (((Real.hasDerivAt_sinh (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2)).const_mul
        (-2 * β)).congr_deriv (by ring)
    have hsum := hs.add (hchain u (by linarith)).2.2.2.1
    have hev : (fun t : ℝ => Φ' t / Φ t) =ᶠ[𝓝 u] fun t : ℝ => -2 * β * Real.sinh (2 * t) + deriv L_c t := by
      filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hu)] with t ht; exact hlog_eq t (Set.mem_Ioi.mp ht).le
    exact hsum.congr_of_eventuallyEq hev
  have hderiv3 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt L2 (L3 u) u := fun u hu => by
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hc2 : HasDerivAt (fun t : ℝ => -4 * β * Real.cosh (2 * t)) (-8 * β * Real.sinh (2 * u)) u :=
      (((Real.hasDerivAt_cosh (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2)).const_mul
        (-4 * β)).congr_deriv (by ring)
    exact hc2.add (hchain u (by linarith)).2.2.2.2.2.1
  have hsinh_ge_two : ∀ u : ℝ, 0 ≤ u → 2 * u ≤ Real.sinh (2 * u) := fun u hu => by
    have hmono : MonotoneOn (fun t : ℝ => Real.sinh (2 * t) - 2 * t) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun t _ => ((((Real.hasDerivAt_sinh (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2)).sub
          ((hasDerivAt_id t).const_mul 2))).differentiableAt.differentiableWithinAt)
        fun t _ => by
          have hd : HasDerivAt (fun s : ℝ => Real.sinh (2 * s) - 2 * s) (2 * (Real.cosh (2 * t) - 1)) t :=
            (((Real.hasDerivAt_sinh (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2)).sub
              ((hasDerivAt_id t).const_mul 2)).congr_deriv (by simp; ring)
          rw [hd.deriv]
          have h1 : 1 ≤ Real.cosh (2 * t) := by linarith [sq_le_cosh_two_sub_one t, sq_nonneg t]
          linarith
    have h0 := hmono (le_refl (0 : ℝ)) hu hu
    simp only [mul_zero, Real.sinh_zero, sub_zero] at h0; linarith
  have hL3_nonpos : ∀ u ∈ Set.Ioi (0 : ℝ), L3 u ≤ 0 := fun u hu => by
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hβ_nn : 0 ≤ β := hβ₀.trans hβ
    dsimp only [L3]
    rcases le_total u (dirichletPrefixEnd D) with hle | hge
    · have hsh := hsinh_ge_two u hu0
      have h1 : -8 * β * Real.sinh (2 * u) ≤ -16 * β₀ * u := by nlinarith
      have h2 := hprefix u ⟨hu0, hle⟩
      linarith
    · have htail := (dirichlet_uniform_tail_logDeriv3_nonpos hD2 hlift ε ((charXVar_ge_two_iff hD2 u).mpr hge)).2.2.2
      have hsh_nn : 0 ≤ Real.sinh (2 * u) := sinh_nonneg_of_nonneg (by linarith)
      nlinarith
  obtain ⟨B, hB_nn, hR_bd⟩ := charRSeries_global_bounded hD2 hlift ε
  have hT0_dom : ∀ A : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      charT0 D ε u * Real.exp (A * u) ≤ M * Real.exp (-u) := fun A => by
    let c_x : ℝ := Real.pi / (D : ℝ)
    have hcx_pos : 0 < c_x := by dsimp only [c_x]; positivity
    let K_a : ℝ := A + charAlpha ε + 1
    refine ⟨4 * Real.exp (K_a ^ 2 / (8 * c_x)), by positivity, fun u hu => ?_⟩
    have hexp_2u : 2 * u ^ 2 ≤ Real.exp (2 * u) := by
      have h3 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * u) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h3
      linarith
    have hquad : 2 * c_x * u ^ 2 ≥ K_a * u - K_a ^ 2 / (8 * c_x) := by
      have hid : 2 * c_x * (u - K_a / (4 * c_x)) ^ 2 = 2 * c_x * u ^ 2 - K_a * u + K_a ^ 2 / (8 * c_x) := by
        field_simp [hcx_pos.ne']; ring
      linarith [mul_nonneg (by linarith : 0 ≤ 2 * c_x) (sq_nonneg (u - K_a / (4 * c_x)))]
    have hlin : (A + charAlpha ε) * u - c_x * Real.exp (2 * u) ≤ K_a ^ 2 / (8 * c_x) - u := by
      have hmul := mul_le_mul_of_nonneg_left hexp_2u hcx_pos.le
      dsimp only [K_a] at hquad ⊢; linarith
    unfold charT0 charXVar; dsimp only [c_x] at hlin
    calc 4 * Real.exp (charAlpha ε * u) * Real.exp (-(Real.pi / (D : ℝ) * Real.exp (2 * u))) * Real.exp (A * u)
        = 4 * Real.exp ((A + charAlpha ε) * u - (Real.pi / (D : ℝ)) * Real.exp (2 * u)) := by
            rw [mul_assoc 4, mul_assoc 4, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * Real.exp (K_a ^ 2 / (8 * c_x) - u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin) (by norm_num)
      _ = 4 * Real.exp (K_a ^ 2 / (8 * c_x)) * Real.exp (-u) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hpow_exp : ∀ (m : ℕ) {u : ℝ}, 0 ≤ u → u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u := fun m {u} hu =>
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
  have heb_le1 : ∀ u : ℝ, e_b u ≤ 1 := fun u => by
    dsimp only [e_b]; rw [Real.exp_le_one_iff]
    have h0 : 0 ≤ Real.cosh (2 * u) - 1 := by linarith [sq_le_cosh_two_sub_one u, sq_nonneg u]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hβ₀.trans hβ]) h0
  have hcPhi_le : ∀ u : ℝ, 0 ≤ u → cPhi u ≤ (1 + B) * charT0 D ε u := fun u hu => by
    dsimp only [cPhi]; rw [charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε u]
    have hT0_nn : 0 ≤ charT0 D ε u := by unfold charT0; positivity
    nlinarith [(abs_le.mp (hR_bd u hu).1).2]
  have hpow_phi_bd : ∀ m : ℕ, ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → u ^ m * Φ u ≤ C * Real.exp (-u) := fun m => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 1
    refine ⟨(1 + B) * (Nat.factorial m : ℝ) * M, fun u hu => ?_⟩
    have hΦ_le_c : Φ u ≤ cPhi u := by
      dsimp only [Φ, coshDampedCharKernel]
      exact mul_le_of_le_one_left (hcPhi_pos u hu).le (heb_le1 u)
    calc u ^ m * Φ u ≤ u ^ m * cPhi u := mul_le_mul_of_nonneg_left hΦ_le_c (pow_nonneg hu _)
      _ ≤ ((Nat.factorial m : ℝ) * Real.exp u) * ((1 + B) * charT0 D ε u) :=
          mul_le_mul (hpow_exp m hu) (hcPhi_le u hu) (hcPhi_pos u hu).le (by positivity)
      _ = (1 + B) * (Nat.factorial m : ℝ) * (charT0 D ε u * Real.exp (1 * u)) := by rw [one_mul]; ring
      _ ≤ (1 + B) * (Nat.factorial m : ℝ) * (M * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left (hMbd u hu) (by positivity)
      _ = (1 + B) * (Nat.factorial m : ℝ) * M * Real.exp (-u) := by ring
  have hint_mom : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * Φ u) (Set.Ioi 0) := fun k => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * k)
    refine (hint_e.const_mul C).mono'
      (((continuous_pow (2 * k)).continuousOn.mul
        (continuousOn_of_forall_continuousAt fun u hu => (hderiv u hu).continuousAt)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le)]
    exact hCbd u (Set.mem_Ioi.mp hu).le
  have hint_der : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0) := fun k => by
    obtain ⟨M, hM_nn, hMbd⟩ := hT0_dom 3
    have hcPhi'_cont : ContinuousOn cPhi' (Set.Ioi 0) := charPhiDeriv_continuousOn hD2 hlift ε
    have hcont_eb : Continuous e_b := continuous_iff_continuousAt.mpr fun u => (he_b_d u).continuousAt
    have hcont_sh : Continuous (fun t : ℝ => -2 * β * Real.sinh (2 * t)) := by fun_prop
    have hcont_cPhi : ContinuousOn cPhi (Set.Ioi 0) :=
      continuousOn_of_forall_continuousAt fun u hu => (hchain u (by linarith [Set.mem_Ioi.mp hu])).2.1.continuousAt
    have hcont_der : ContinuousOn Φ' (Set.Ioi 0) :=
      (hcont_eb.continuousOn.mul hcPhi'_cont).add ((hcont_sh.continuousOn.mul hcont_eb.continuousOn).mul hcont_cPhi)
    let K_d : ℝ := ((2 + 4) * (1 + B) + B) + 2 * β * (1 + B)
    have hβ_nn : 0 ≤ β := hβ₀.trans hβ
    have hK_nn : 0 ≤ K_d := by dsimp only [K_d]; nlinarith
    refine (hint_e.const_mul (K_d * (Nat.factorial (2 * k + 1) : ℝ) * M)).mono'
      (((continuous_pow (2 * k + 1)).continuousOn.mul hcont_der).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    have hcder_le : |cPhi' u| ≤ ((2 + 4) * (1 + B) + B) * charT0 D ε u * Real.exp (2 * u) := by
      dsimp only [cPhi', charPhiDeriv]
      have hT0_nn : 0 ≤ charT0 D ε u := by unfold charT0; positivity
      have hx_le : charXVar D u ≤ 2 * Real.exp (2 * u) := by
        unfold charXVar
        have hpiD : Real.pi / (D : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hD_pos]; linarith [Real.pi_lt_four, show (2 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD2]
        nlinarith [Real.exp_pos (2 * u)]
      have hα_bd : 0 ≤ charAlpha ε ∧ charAlpha ε ≤ 2 := by cases ε <;> unfold charAlpha <;> norm_num
      have hx_nn : 0 ≤ charXVar D u := by unfold charXVar; positivity
      have hR0 := abs_le.mp (hR_bd u hu0).1
      have h1 : |charAlpha ε - 2 * charXVar D u| ≤ (2 + 4) * Real.exp (2 * u) := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |1 + charRSeries D χZ ε 0 u| ≤ 1 + B := by rw [abs_le]; constructor <;> linarith
      have hbr : |(charAlpha ε - 2 * charXVar D u) * (1 + charRSeries D χZ ε 0 u) + charRSeries D χZ ε 1 u| ≤
          ((2 + 4) * (1 + B) + B) * Real.exp (2 * u) :=
        (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (charAlpha ε - 2 * charXVar D u), (hR_bd u hu0).2])
      rw [abs_mul, abs_of_nonneg hT0_nn]; nlinarith
    have heb'_le : |e_b' u * cPhi u| ≤ 2 * β * (1 + B) * charT0 D ε u * Real.exp (2 * u) := by
      dsimp only [e_b']
      have hsh : |Real.sinh (2 * u)| ≤ Real.exp (2 * u) := abs_sinh_le_exp_of_nonneg (by linarith)
      have hβ_nn : 0 ≤ β := hβ₀.trans hβ
      rw [abs_mul, abs_mul, abs_of_pos (he_b_pos u), abs_of_pos (hcPhi_pos u hu0),
        abs_mul, show (-2 : ℝ) * β = -(2 * β) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * β)]
      have h1 : 2 * β * |Real.sinh (2 * u)| * e_b u ≤ 2 * β * Real.exp (2 * u) := by
        calc 2 * β * |Real.sinh (2 * u)| * e_b u ≤ 2 * β * Real.exp (2 * u) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsh (by linarith)) (heb_le1 u) (he_b_pos u).le (by positivity)
          _ = 2 * β * Real.exp (2 * u) := by ring
      calc 2 * β * |Real.sinh (2 * u)| * e_b u * cPhi u
          ≤ (2 * β * Real.exp (2 * u)) * ((1 + B) * charT0 D ε u) :=
            mul_le_mul h1 (hcPhi_le u hu0) (hcPhi_pos u hu0).le (by positivity)
        _ = 2 * β * (1 + B) * charT0 D ε u * Real.exp (2 * u) := by ring
    have hΦ'_bd : |Φ' u| ≤ K_d * charT0 D ε u * Real.exp (2 * u) := by
      dsimp only [Φ']
      have h1 : |e_b u * cPhi' u| ≤ ((2 + 4) * (1 + B) + B) * charT0 D ε u * Real.exp (2 * u) := by
        rw [abs_mul, abs_of_pos (he_b_pos u)]
        calc e_b u * |cPhi' u| ≤ 1 * (((2 + 4) * (1 + B) + B) * charT0 D ε u * Real.exp (2 * u)) :=
              mul_le_mul (heb_le1 u) hcder_le (abs_nonneg _) (by positivity)
          _ = _ := by ring
      exact (abs_add_le _ _).trans (by dsimp only [K_d]; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    calc u ^ (2 * k + 1) * |Φ' u|
        ≤ ((Nat.factorial (2 * k + 1) : ℝ) * Real.exp u) * (K_d * charT0 D ε u * Real.exp (2 * u)) :=
          mul_le_mul (hpow_exp (2 * k + 1) hu0) hΦ'_bd (abs_nonneg _) (by positivity)
      _ = K_d * (Nat.factorial (2 * k + 1) : ℝ) * (charT0 D ε u * Real.exp (3 * u)) := by
          have he3 : Real.exp u * Real.exp (2 * u) = Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination K_d * (Nat.factorial (2 * k + 1) : ℝ) * charT0 D ε u * he3
      _ ≤ K_d * (Nat.factorial (2 * k + 1) : ℝ) * (M * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left (hMbd u hu0) (by positivity)
      _ = K_d * (Nat.factorial (2 * k + 1) : ℝ) * M * Real.exp (-u) := by ring
  have htend : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0) := fun k => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * k + 1)
    exact squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (mul_pos (he_b_pos u) (hcPhi_pos u hu)).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hCbd u hu)
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
  exact kernel_all_n_turan_of_log_deriv3_nonpos hpos hcont0 hderiv hΦ'_0 hL1_cont0 hderiv2 hderiv3
    hL3_nonpos hint_mom hint_der htend n

/-- **Undamped Prefix-to-Global `L''' ≤ 0` Corollary (`β₀ = β = 0`):**
    If `1 + R_0(t) > 0` for `t > -1/10` and `(log ∘ charPolyaKernel)''' ≤ 0` on the compact
    prefix `[0, (1 / 2) * log (2 * D / π)]`, then `charPolyaJensenGamma D χZ ε` satisfies
    all-`n` degree-2 Turán hyperbolicity unconditionally! -/
theorem dirichlet_all_n_turan_of_prefix_logDeriv3_nonpos
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {ε : CharParity}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (hpar : (ε = .even0 ∧ χ.Even) ∨ (ε = .odd1 ∧ χ.Odd))
    (h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries D χZ ε 0 t)
    (hprefix : ∀ u ∈ Set.Icc (0 : ℝ) (dirichletPrefixEnd D),
      iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u ≤ 0) (n : ℕ) :
    let γ := charPolyaJensenGamma D χZ ε
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have h0 := coshDamped_dirichlet_infinite_family_all_n_turan hD2 hprim hinv hroot hlift hpar
    h1R_pos (β₀ := 0) (β := 0) le_rfl le_rfl (fun u hu => by simpa only [mul_zero, zero_mul] using hprefix u hu) n
  have hker : coshDampedCharKernel D χZ ε 0 = charPolyaKernel D χZ ε := by
    funext u; simp only [coshDampedCharKernel, neg_zero, zero_mul, Real.exp_zero, one_mul]
  have hpt : ∀ k : ℕ, ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * coshDampedCharKernel D χZ ε 0 u =
      charPolyaJensenGamma D χZ ε k := fun k => by
    unfold charPolyaJensenGamma; rw [hker]
  have hfun : (fun k : ℕ => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * coshDampedCharKernel D χZ ε 0 u) =
      charPolyaJensenGamma D χZ ε := funext hpt
  simpa only [hfun, hpt] using h0

end

#print axioms dirichlet_uniform_tail_logDeriv3_nonpos
#print axioms coshDamped_dirichlet_infinite_family_all_n_turan
#print axioms dirichlet_all_n_turan_of_prefix_logDeriv3_nonpos

end ExactFlickerTheorem.RiemannHypothesis.Research.DirichletUniformTailAndDampedTuranEngine
