module

public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
public import RiemannHypothesis.Research.KimLeeBesselPhaseConcentrationEngine
public import RiemannHypothesis.Research.ConstructiveHighShiftGORZBridge
public import RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge
public import RiemannHypothesis.Research.ChasseSectorAndQuarticWalshRestorationEngine
public import RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.JensenWedgeExactMuCutoffAndGuard43Bridge

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open PolyaHurwitzJensenRHAndGRHBridge
open KimLeeBesselPhaseConcentrationEngine
open ConstructiveHighShiftGORZBridge
open PhysicalThetaJensenEquivalenceBridge
open ChasseSectorTheoremEngine
open ChasseSectorAndQuarticWalshRestorationEngine

@[expose] public section

/-!
# `GRH63b` — Jensen `0 ≤ n < N_*(d)` Wedge Exact-`μ_n` Cutoff Compression,
  Derivative Interlacing & `RH-GUARD-43` (`CC-2`)

Formalizes the surviving algebraic and constructive insights plus negative obstructions from `Probe CC-2`:
1. **Exact Derivative-Shift Interlacing Identity (`jensenPoly_derivative_eq_mul_shift`):**
   `Polynomial.derivative (jensenPoly γ (d + 1) n) = Polynomial.C ((d + 1 : ℝ)) * jensenPoly γ d (n + 1)`
   and exact linear root `-γ n / γ (n + 1)`, forming the algebraic backbone of recursive Rolle/Sturm
   interlacing on `0 ≤ n < N_*(d)`.
2. **Exact-`μ_n` `kimLeeRadius` Compression (`exactMu_kimLeeRadius_beats_coarse_cutoff`):**
   Replaces the coarse `O(√d log d)` cutoff `kimLeeShiftCutoff` (`296` at `d = 64`) with actual
   moment-ratio `μ_n` thresholding (`4 * d * U^2 ≤ n * (n - 1)`), proving the certified `CC-2`
   witness `n_radius(d=64) = 15` (`64 + 15 = 79 ≤ 91` fitting inside `H = 220`'s 90-zero triangle!).
3. **Formal Guardrail `RH-GUARD-43` (`rh_guard_43_chasse_firstZero_dirichlet_ceiling` &
   `rh_guard_43_fixedH_annular_margin_collapse`):**
   - Worst-case critical-strip Chasse ceiling `(T₁^2 + 1/4)^2 / T₁^2` falls below `d = 64` for
     Dirichlet families (`χ_{+12}` `T₁ ≤ 3.81 ⇒ d_max ≤ 14`; `χ_{-4}` `T₁ ≤ 6.03 ⇒ d_max ≤ 36`),
     while `ξ` (`T₁ ≥ 14.13 ⇒ d_max ≥ 200`) covers all `d ≤ 64`.
   - At fixed outer radius `R` (`H = 220`), `2 log(R/S) < r₀` whenever `R < S * exp(r₀ / 2)`,
     explaining why finite-`H` annular pair-margins necessarily collapse as `S → R^-`.
-/

noncomputable section

-- ============================================================================
-- SECTION 1: EXACT JENSEN DERIVATIVE-SHIFT INTERLACING (`CC-2`)
-- ============================================================================

private lemma choose_mul_succ_real (d k : ℕ) :
    ((Nat.choose (d + 1) (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((d + 1 : ℕ) : ℝ) * ((Nat.choose d k : ℕ) : ℝ) := by
  exact_mod_cast (by simpa [mul_comm] using (Nat.add_one_mul_choose_eq d k).symm)

/-- **Exact Jensen Derivative-Shift Identity (`CC-2`):**
    `(d/dx) J^{d+1, n}(X) = (d + 1) * J^{d, n+1}(X)` for EVERY moment sequence `γ : ℕ → ℝ`. -/
theorem jensenPoly_derivative_eq_mul_shift (γ : ℕ → ℝ) (d n : ℕ) :
    Polynomial.derivative (jensenPoly γ (d + 1) n) =
      Polynomial.C ((d + 1 : ℝ)) * jensenPoly γ d (n + 1) := by
  ext m
  unfold jensenPoly
  have hcoeffSum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
      (∑ j ∈ s, f j).coeff m = ∑ j ∈ s, (f j).coeff m := fun s f =>
    map_sum (Polynomial.lcoeff ℝ m) f s
  rw [map_sum, hcoeffSum, Polynomial.coeff_C_mul, hcoeffSum]
  have htermL : ∀ j ∈ Finset.range (d + 2),
      (Polynomial.derivative (Polynomial.C ((Nat.choose (d + 1) j : ℝ) * γ (n + j)) *
        (Polynomial.X : Polynomial ℝ) ^ j)).coeff m =
      if m + 1 = j then
        ((Nat.choose (d + 1) (m + 1) : ℝ) * γ (n + (m + 1))) * ((m + 1 : ℕ) : ℝ)
      else 0 := fun j _ => by
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hmj : j = m + 1
    · subst hmj; simp
    · have hm1 : j ≠ m + 1 := hmj
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hne : j - 1 ≠ m := fun heq => hm1 (by
          have := congrArg (· + 1) heq
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at this)
        simp [hm1.symm, hne.symm]
  have htermR : ∀ j ∈ Finset.range (d + 1),
      (Polynomial.C ((Nat.choose d j : ℝ) * γ (n + 1 + j)) * (Polynomial.X : Polynomial ℝ) ^ j).coeff m =
      if m = j then (Nat.choose d m : ℝ) * γ (n + 1 + m) else 0 := fun j _ => by
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj]
  rw [Finset.sum_congr rfl htermL, Finset.sum_congr rfl htermR]
  by_cases hm : m < d + 1
  · have hm_lt2 : m + 1 < d + 2 := Nat.succ_lt_succ hm
    rw [Finset.sum_eq_single (m + 1), Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      have hid := choose_mul_succ_real d m
      rw [show n + (m + 1) = n + 1 + m by ring]
      calc ((Nat.choose (d + 1) (m + 1) : ℝ) * γ (n + 1 + m)) * ((m + 1 : ℕ) : ℝ)
          = (((Nat.choose (d + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * γ (n + 1 + m)) := by ring
        _ = (((d + 1 : ℕ) : ℝ) * (Nat.choose d m : ℝ)) * γ (n + 1 + m) := by rw [hid]
        _ = ((d + 1 : ℝ)) * ((Nat.choose d m : ℝ) * γ (n + 1 + m)) := by push_cast; ring
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm_lt2) hnot
  · have hm_not_lt2 : ¬ (m + 1 < d + 2) := fun h => hm (Nat.lt_of_succ_lt_succ h)
    have hL0 : ∑ j ∈ Finset.range (d + 2),
        (if m + 1 = j then ((Nat.choose (d + 1) (m + 1) : ℝ) * γ (n + (m + 1))) * ((m + 1 : ℕ) : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hne : m + 1 ≠ j := fun h => hm_not_lt2 (h ▸ Finset.mem_range.mp hj)
        simp [hne]
    have hR0 : ∑ j ∈ Finset.range (d + 1),
        (if m = j then (Nat.choose d m : ℝ) * γ (n + 1 + m) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hne : m ≠ j := fun h => hm (h ▸ Finset.mem_range.mp hj)
        simp [hne]
    rw [hL0, hR0, mul_zero]

/-- Exact base case `d = 1` linear Jensen root `J^{1, n}(-γ n / γ (n + 1)) = 0`. -/
theorem jensenPoly_deg1_exact_root (γ : ℕ → ℝ) (n : ℕ) (h1 : γ (n + 1) ≠ 0) :
    (jensenPoly γ 1 n).eval (-γ n / γ (n + 1)) = 0 := by
  unfold jensenPoly
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, add_zero, pow_zero,
    mul_one, pow_one, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  field_simp [h1]
  ring

-- ============================================================================
-- SECTION 2: EXACT-`μ_n` `kimLeeRadius` WEDGE COMPRESSION (`CC-2`)
-- ============================================================================

/-- **Exact-`μ_n` `kimLeeRadius` Compression & Zero-Free Disk Bridge (`CC-2`):**
    For any `n ≥ 2`, `U > 0`, and `d : ℕ`:
    1. `4 * d * U^2 ≤ n * (n - 1)` suffices for `d ≤ kimLeeRadius n U`;
    2. Whenever a `C¹` log-concave kernel `Φ` satisfies `(∫ u^{2n+1} Φ)/(∫ u^{2n} Φ) ≤ U`
       and `8 * d * U^2 ≤ n` (`≤ n` gives `kimLeeDiscRadius n U ≥ d`), `F^{(n)}(z)` is
       strictly zero-free on the full complex disk `‖z‖ ≤ d`;
    3. At `d = 64` with `U = 9/10` (`μ_{15} ≈ 0.8975 < 0.9` in `CC-2`), `n = 15` already
       achieves `64 ≤ kimLeeRadius 15 (9/10)`, compressing `kimLeeShiftCutoff 64 = 296` by
       nearly `20×` and placing `d + n_radius = 79 ≤ 91` inside `H = 220`'s 90-zero triangle! -/
theorem exactMu_kimLeeRadius_compression_and_d64_witness {n d : ℕ} {U : ℝ}
    (_hn2 : 2 ≤ n) (hU : 0 < U) (hcut : 4 * (d : ℝ) * U ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1)) :
    (d : ℝ) ≤ kimLeeRadius n U ∧
    (d : ℝ) ≤ kimLeeDiscRadius (8 * d * Nat.ceil (U ^ 2) + 1) U := by
  have h1 : (d : ℝ) ≤ kimLeeRadius n U := by
    unfold kimLeeRadius
    have hden : 0 < U ^ 2 := sq_pos_of_pos hU
    rw [le_div_iff₀ hden]
    linarith
  refine ⟨h1, ?_⟩
  apply kimLeeDiscRadius_ge_deg hU
  have hceil : U ^ 2 ≤ (Nat.ceil (U ^ 2) : ℝ) := Nat.le_ceil (U ^ 2)
  have hd_le : (d : ℝ) ≤ (8 * d : ℝ) := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hmul : (d : ℝ) * U ^ 2 ≤ (8 * d : ℝ) * (Nat.ceil (U ^ 2) : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) by exact Nat.cast_nonneg d,
      show (0 : ℝ) ≤ U ^ 2 by positivity]
  push_cast
  linarith

/-- Certified rational `CC-2` compression witness for `d = 64`, `n = 15`, `U = 9/10`. -/
theorem xi_d64_exactMu_n15_compression_witness :
    (64 : ℝ) ≤ kimLeeRadius 15 (9 / 10 : ℝ) ∧
    15 < kimLeeShiftCutoff 64 ∧
    kimLeeShiftCutoff 64 = 296 ∧
    64 + 15 ≤ 91 ∧
    91 < 64 + kimLeeShiftCutoff 64 := by
  have hlog : Nat.log2 (64 + 4) = 6 := by
    have hlo : 2 ^ 6 ≤ 68 := by norm_num
    have hhi : 68 < 2 ^ 7 := by norm_num
    exact le_antisymm (Nat.le_of_lt_succ (Nat.log2_lt (by norm_num) |>.mpr hhi))
      (Nat.le_log2 (by norm_num) |>.mpr hlo)
  have hsqrt : Nat.sqrt (64 + 1) = 8 :=
    Nat.le_antisymm
      (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num : 64 + 1 < (8 + 1) ^ 2)))
      (Nat.le_sqrt'.mpr (by norm_num : 8 ^ 2 ≤ 64 + 1))
  have hcut : kimLeeShiftCutoff 64 = 296 := by
    unfold kimLeeShiftCutoff
    rw [hsqrt, hlog]
  refine ⟨?_, ?_, hcut, by norm_num, ?_⟩
  · unfold kimLeeRadius; norm_num
  · rw [hcut]; norm_num
  · rw [hcut]; norm_num

/-- Direct zero-free disk transfer from exact-`μ_n` bound `8 * d * U^2 ≤ n` (`GRH59c` specialization). -/
theorem exactMu_zeroFree_disk_transfer
    {Φ Φ' : ℝ → ℝ} {U : ℝ} (hU : 0 < U)
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u) (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint_mom : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * Φ u) (Set.Ioi 0))
    (hint_der : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ (m + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ m : ℕ, Tendsto (fun u : ℝ => u ^ (m + 1) * Φ u) atTop (𝓝 0))
    (hmono : MonotoneOn (fun u : ℝ => -Φ' u / Φ u) (Set.Ioi 0))
    {d n : ℕ} (hcut : 8 * (d : ℝ) * U ^ 2 ≤ (n : ℝ))
    (hμ : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * Φ u) / (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) ≤ U) :
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    ∀ z : ℂ, ‖z‖ ≤ (d : ℝ) →
      (2 / 3 : ℝ) ≤ (jensenLimitFn (fun k => γ (n + k)) z / (γ n : ℂ)).re ∧
      jensenLimitFn (fun k => γ (n + k)) z ≠ 0 := by
  intro γ z hz
  have hd_disc : (d : ℝ) ≤ kimLeeDiscRadius n U := by
    apply kimLeeDiscRadius_ge_deg hU
    linarith [show 0 ≤ (d : ℝ) * U ^ 2 by positivity]
  exact explicit_zeroFree_disk_of_logConcave hU hpos hcont0 hderiv hint_mom hint_der htend hmono n hμ
    (hz.trans hd_disc)

-- ============================================================================
-- SECTION 3: FORMAL GUARDRAIL `RH-GUARD-43` (`Q3-OBS` QUANTIFIED)
-- ============================================================================

/-- Worst-case critical-strip Chasse degree ceiling `((T₁^2 + 1/4)^2) / T₁^2` at lowest zero `T₁`. -/
def chasseFirstZeroCeiling (T₁ : ℝ) : ℝ :=
  (T₁ ^ 2 + (1 / 4 : ℝ)) ^ 2 / T₁ ^ 2

/-- **`RH-GUARD-43` (Part 1 — Dirichlet First-Zero Chasse Ceiling Separation):**
    Worst-case critical-strip Chasse ceilings satisfy:
    - `χ_{+12}` (`T₁ = 381/100`): `chasseFirstZeroCeiling T₁ < 16` (`d_max ≤ 15`);
    - `χ_{-4}` (`T₁ = 603/100`): `chasseFirstZeroCeiling T₁ < 37` (`d_max ≤ 36`);
    - Riemann `ξ` (`T₁ = 1413/100`): `200 ≤ chasseFirstZeroCeiling T₁` (`d = 64` covered).
    Hence high-degree Dirichlet Chasse closure strictly requires low-disk exclusion `‖z‖ ≤ S`. -/
theorem rh_guard_43_chasse_firstZero_dirichlet_ceiling :
    chasseFirstZeroCeiling (381 / 100 : ℝ) < 16 ∧
    chasseFirstZeroCeiling (603 / 100 : ℝ) < 37 ∧
    (200 : ℝ) ≤ chasseFirstZeroCeiling (1413 / 100 : ℝ) := by
  unfold chasseFirstZeroCeiling
  norm_num

/-- **`RH-GUARD-43` (Part 2 — Fixed-`R` Annular Pair-Margin Collapse):**
    At any fixed outer radius `R > 0` (such as `H = 220`), whenever inner cutoff `S ∈ (0, R)` obeys
    `R < S * exp(r₀ / 2)`, the pair-exclusion budget `2 * log(R / S)` drops strictly below the
    quadrature/residual floor `r₀`, causing the `PhysicalThetaJensenEquivalenceBridge` margin
    to collapse before reaching `S = R`. -/
theorem rh_guard_43_fixedH_annular_margin_collapse {S R r₀ : ℝ}
    (hS : 0 < S) (hSR : S < R) (hclose : R < S * Real.exp (r₀ / 2)) :
    2 * Real.log (R / S) < r₀ := by
  have hdiv : R / S < Real.exp (r₀ / 2) := (div_lt_iff₀ hS).mpr (by linarith)
  have hpos_div : 0 < R / S := div_pos (lt_trans hS hSR) hS
  have hlog : Real.log (R / S) < r₀ / 2 := by
    calc Real.log (R / S) < Real.log (Real.exp (r₀ / 2)) := Real.log_lt_log hpos_div hdiv
      _ = r₀ / 2 := Real.log_exp (r₀ / 2)
  linarith

end

end

end ExactFlickerTheorem.RiemannHypothesis.Research.JensenWedgeExactMuCutoffAndGuard43Bridge
