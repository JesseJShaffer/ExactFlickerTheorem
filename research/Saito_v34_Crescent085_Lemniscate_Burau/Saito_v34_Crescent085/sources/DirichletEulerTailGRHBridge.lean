module

public import RiemannHypothesis.Research.ZetaEulerTailStabilizationBridge
public import RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirichletEulerTailGRHBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators LSeries.notation
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaEulerTailStabilizationBridge

@[expose] public section

/-!
# `GRH62b` — Non-Principal Dirichlet `L(s, χ)` Euler-Tail GRH Bridge

Formalizes the finite Dirichlet Euler prime filter `dirichletEulerPrimeFilter χ B s := ∏_{p ≤ B} (1 - χ(p) p^{-s})`
and tail `dirichletEulerTail χ B s := dirichletEulerPrimeFilter χ B s * L(s, χ)` (`L_{>B}(s, χ)`):
1. Prime-step & composite no-op laws (`dirichletEulerTail_succ_prime`, `dirichletEulerTail_succ_not_prime`).
2. Unconditional non-vanishing, envelope bounds, & zero preservation on `Re(s) > 0` & `#085` disk.
3. Quantitative `σ > 1` tail bound `(B+1)^{-σ} + (B+1)^{1-σ}/(σ-1)` and convergence `L_{>B}(s, χ) → 1`.
4. Exact log-derivative peeling (`-L_{>B}'/L_{>B} = -L'/L - dirichletEulerFilterLogDeriv`).
5. Unconditional `GRH60b` Stechkin transfer (`1/1410`, `1/2700` non-real; `1/15000` off-real real `χ`).
6. Non-vacuous non-principal (`χ ≠ 1`) Conrad-style `DirichletEulerTailGRHContract χ → DirichletGRH`
   and `#085` unit-disk equivalence `dirichletEulerTailGRHContract_iff_unitDisk`.
-/

noncomputable section

-- ============================================================================
-- SECTION 1: CORE DEFINITIONS & PRIME-STEP / COMPOSITE NO-OP LAWS
-- ============================================================================

/-- Finite Dirichlet Euler prime filter `E_{B,χ}(s) = ∏_{p ≤ B} (1 - χ(p) p^{-s})`. -/
def dirichletEulerPrimeFilter {q : ℕ} (χ : DirichletCharacter ℂ q) (B : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ primeFinsetUpTo B, (1 - χ p * (p : ℂ) ^ (-s))

/-- Dirichlet `L`-function Euler tail `L_{>B}(s, χ) = E_{B,χ}(s) * L(s, χ)`. -/
def dirichletEulerTail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ) (s : ℂ) : ℂ :=
  dirichletEulerPrimeFilter χ B s * DirichletCharacter.LFunction χ s

/-- Positive logarithmic derivative `E_{B,χ}'(s) / E_{B,χ}(s)`. -/
def dirichletEulerFilterLogDeriv {q : ℕ} (χ : DirichletCharacter ℂ q) (B : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeFinsetUpTo B,
    χ p * (Real.log p : ℂ) * (p : ℂ) ^ (-s) / (1 - χ p * (p : ℂ) ^ (-s))

/-- Non-vacuous non-principal Conrad-style Euler-tail GRH contract (`χ ≠ 1` excludes `s = 1` pole). -/
def DirichletEulerTailGRHContract {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  χ ≠ 1 ∧ ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
    Filter.Tendsto (fun B : ℕ => dirichletEulerTail χ B s) Filter.atTop (nhds 1)

/-- Non-vacuous `#085` unit-disk Euler-tail GRH contract for `χ ≠ 1` (`1 / (1 - u)` chart). -/
def DirichletEulerTailUnitDiskGRHContract {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  χ ≠ 1 ∧ ∀ u : ℂ, ‖u‖ < 1 →
    Filter.Tendsto (fun B : ℕ => dirichletEulerTail χ B (1 / (1 - u))) Filter.atTop (nhds 1)

theorem dirichletEulerPrimeFilter_succ_prime {q : ℕ} (χ : DirichletCharacter ℂ q)
    {B : ℕ} (hp : (B + 1).Prime) (s : ℂ) :
    dirichletEulerPrimeFilter χ (B + 1) s =
      (1 - χ (B + 1 : ℕ) * ((B + 1 : ℕ) : ℂ) ^ (-s)) * dirichletEulerPrimeFilter χ B s := by
  unfold dirichletEulerPrimeFilter
  rw [primeFinsetUpTo_succ_prime hp, Finset.prod_insert (not_mem_primeFinsetUpTo_succ B)]

theorem dirichletEulerPrimeFilter_succ_not_prime {q : ℕ} (χ : DirichletCharacter ℂ q)
    {B : ℕ} (hnp : ¬ (B + 1).Prime) (s : ℂ) :
    dirichletEulerPrimeFilter χ (B + 1) s = dirichletEulerPrimeFilter χ B s := by
  unfold dirichletEulerPrimeFilter; rw [primeFinsetUpTo_succ_not_prime hnp]

theorem dirichletEulerTail_succ_prime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {B : ℕ} (hp : (B + 1).Prime) (s : ℂ) :
    dirichletEulerTail χ (B + 1) s =
      (1 - χ (B + 1 : ℕ) * ((B + 1 : ℕ) : ℂ) ^ (-s)) * dirichletEulerTail χ B s := by
  unfold dirichletEulerTail; rw [dirichletEulerPrimeFilter_succ_prime χ hp s, mul_assoc]

theorem dirichletEulerTail_succ_not_prime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {B : ℕ} (hnp : ¬ (B + 1).Prime) (s : ℂ) :
    dirichletEulerTail χ (B + 1) s = dirichletEulerTail χ B s := by
  unfold dirichletEulerTail; rw [dirichletEulerPrimeFilter_succ_not_prime χ hnp s]

-- ============================================================================
-- SECTION 2: NON-VANISHING, ZERO PRESERVATION & `Re(s) > 1` CONVERGENCE
-- ============================================================================

private lemma norm_char_mul_cpow_lt_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) :
    ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
  calc ‖χ p * (p : ℂ) ^ (-s)‖ = ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
    _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right (χ.norm_le_one p) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact norm_nat_cpow_neg_lt_one_of_re_pos hp hs

theorem dirichletEulerPrimeFilter_ne_zero_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    dirichletEulerPrimeFilter χ B s ≠ 0 := by
  unfold dirichletEulerPrimeFilter
  exact Finset.prod_ne_zero_iff.mpr fun p hp => one_sub_ne_zero_of_norm_lt_one
    (norm_char_mul_cpow_lt_one χ (primeFinsetUpTo_mem_prime hp).one_lt hs)

theorem dirichletEulerTail_eq_zero_iff_of_re_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    dirichletEulerTail χ B s = 0 ↔ DirichletCharacter.LFunction χ s = 0 := by
  unfold dirichletEulerTail
  exact mul_eq_zero_iff_left (dirichletEulerPrimeFilter_ne_zero_of_re_pos χ B hs)

theorem dirichletEulerTail_eq_zero_iff_on_unitDisk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (B : ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    dirichletEulerTail χ B (1 / (1 - u)) = 0 ↔ DirichletCharacter.LFunction χ (1 / (1 - u)) = 0 := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  exact dirichletEulerTail_eq_zero_iff_of_re_pos χ B (by linarith [(unitDisk_re_gt_half_iff hu1).mp hu])

/-- Quantitative `σ > 1` Dirichlet Euler-tail convergence rate reusing `GRH62a`. -/
theorem norm_dirichletEulerTail_sub_one_le_of_one_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) {B : ℕ} (hB : 1 ≤ B) :
    ‖dirichletEulerTail χ B s - 1‖ ≤
      ((B + 1 : ℕ) : ℝ) ^ (-s.re) + ((B + 1 : ℕ) : ℝ) ^ (1 - s.re) / (s.re - 1) := by
  let f : ℕ →*₀ ℂ := dirichletSummandHom χ (ne_zero_of_one_lt_re hs)
  have hf_prod : dirichletEulerPrimeFilter χ B s = ∏ p ∈ primeFinsetUpTo B, (1 - f p) := rfl
  unfold dirichletEulerTail
  rw [hf_prod, DirichletCharacter.LFunction_eq_LSeries χ hs, ← tsum_dirichletSummand χ hs]
  refine norm_completely_multiplicative_tail_sub_one_le f hs hB fun n hn => ?_
  dsimp only [f, dirichletSummandHom]
  rw [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, norm_mul]
  calc ‖χ n‖ * ‖(n : ℂ) ^ (-s)‖ ≤ 1 * ‖(n : ℂ) ^ (-s)‖ :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one n) (norm_nonneg _)
    _ = (n : ℝ) ^ (-s.re) := by rw [one_mul, norm_nat_cpow_neg_eq hn s]

/-- Unconditional convergence `L_{>B}(s, χ) → 1` on `Re(s) > 1`. -/
theorem tendsto_dirichletEulerTail_one_of_one_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto (fun B : ℕ => dirichletEulerTail χ B s) Filter.atTop (nhds 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have ht1 : Filter.Tendsto (fun B : ℕ => ((B + 1 : ℕ) : ℝ) ^ (-s.re)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht2 : Filter.Tendsto (fun B : ℕ => ((B + 1 : ℕ) : ℝ) ^ (1 - s.re) / (s.re - 1))
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re - 1)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [neg_sub, zero_div] using h0.div_const (s.re - 1)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun B hB => norm_dirichletEulerTail_sub_one_le_of_one_lt_re χ hs hB⟩)
    (by simpa using ht1.add ht2)

-- ============================================================================
-- SECTION 3: LOG-DERIVATIVE PEELING & `GRH60b` STECHKIN TRANSFER
-- ============================================================================

theorem hasDerivAt_dirichletEulerPrimeFilter {q : ℕ} (χ : DirichletCharacter ℂ q)
    (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (dirichletEulerPrimeFilter χ B)
      (dirichletEulerPrimeFilter χ B s * dirichletEulerFilterLogDeriv χ B s) s := by
  unfold dirichletEulerPrimeFilter dirichletEulerFilterLogDeriv
  refine hasDerivAt_finset_prod_logDeriv (primeFinsetUpTo B)
    (fun p z => 1 - χ p * (p : ℂ) ^ (-z))
    (fun p => χ p * (Real.log p : ℂ) * (p : ℂ) ^ (-s)) s fun p hp => ?_
  have hpp : p.Prime := primeFinsetUpTo_mem_prime hp
  have hcpow : HasDerivAt (fun z : ℂ => (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s :=
    (hasDerivAt_id s).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hpp.ne_zero))
  have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  refine ⟨?_, one_sub_ne_zero_of_norm_lt_one (norm_char_mul_cpow_lt_one χ hpp.one_lt hs)⟩
  convert (hasDerivAt_const s (1 : ℂ)).sub ((hasDerivAt_const s (χ p)).mul hcpow) using 1
  rw [zero_mul, zero_add, hlog]; ring

theorem deriv_dirichletEulerPrimeFilter_div {q : ℕ} (χ : DirichletCharacter ℂ q)
    (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    deriv (dirichletEulerPrimeFilter χ B) s / dirichletEulerPrimeFilter χ B s =
      dirichletEulerFilterLogDeriv χ B s := by
  rw [(hasDerivAt_dirichletEulerPrimeFilter χ B hs).deriv]
  exact mul_div_cancel_left₀ _ (dirichletEulerPrimeFilter_ne_zero_of_re_pos χ B hs)

theorem deriv_dirichletEulerTail_div_eq_add {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (B : ℕ) {s : ℂ} (hs : 0 < s.re) (hdiff : s ≠ 1 ∨ χ ≠ 1)
    (hL : DirichletCharacter.LFunction χ s ≠ 0) :
    deriv (dirichletEulerTail χ B) s / dirichletEulerTail χ B s =
      deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s +
        dirichletEulerFilterLogDeriv χ B s := by
  have hLD : HasDerivAt (dirichletEulerTail χ B)
      (dirichletEulerPrimeFilter χ B s * dirichletEulerFilterLogDeriv χ B s *
        DirichletCharacter.LFunction χ s +
        dirichletEulerPrimeFilter χ B s * deriv (DirichletCharacter.LFunction χ) s) s := by
    unfold dirichletEulerTail
    exact (hasDerivAt_dirichletEulerPrimeFilter χ B hs).mul
      (DirichletCharacter.differentiableAt_LFunction χ s hdiff).hasDerivAt
  rw [hLD.deriv]; unfold dirichletEulerTail
  field_simp [dirichletEulerPrimeFilter_ne_zero_of_re_pos χ B hs, hL]; ring

theorem neg_deriv_dirichletEulerTail_div_eq_sub {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (B : ℕ) {s : ℂ} (hs : 0 < s.re) (hdiff : s ≠ 1 ∨ χ ≠ 1)
    (hL : DirichletCharacter.LFunction χ s ≠ 0) :
    -deriv (dirichletEulerTail χ B) s / dirichletEulerTail χ B s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
        dirichletEulerFilterLogDeriv χ B s := by
  rw [neg_div, neg_div, deriv_dirichletEulerTail_div_eq_add χ B hs hdiff hL]; ring

private lemma one_lt_log_char_arg {q : ℕ} [NeZero q] (t : ℝ) :
    1 < Real.log ((q : ℝ) * (|t| + 3)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  exact lt_of_lt_of_le one_lt_log_three
    (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t]))

/-- Unconditional `GRH60b` non-real Stechkin zero-free transfer (`1/1410` & `1/2700`). -/
theorem dirichletEulerTail_ne_zero_nonreal_stechkin_k4 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 ≠ 1) (B : ℕ) :
    (∀ {s : ℂ}, ((χ ^ 3 ≠ 1 ∧ χ ^ 4 ≠ 1) ∨ 1 / 2 ≤ |s.im|) →
      1 - 1 / (1410 * Real.log ((q : ℝ) * (|s.im| + 3))) ≤ s.re →
      dirichletEulerTail χ B s ≠ 0) ∧
    (∀ {s : ℂ}, 1 - 1 / (2700 * Real.log ((q : ℝ) * (|s.im| + 3))) ≤ s.re →
      dirichletEulerTail χ B s ≠ 0) := by
  have hst := dirichletL_nonreal_stechkin_k4_zero_free hχ2
  refine ⟨fun {s} hcond hs => ?_, fun {s} hs => ?_⟩
  · have hL := one_lt_log_char_arg (q := q) s.im
    have hdiv : 1 / (1410 * Real.log ((q : ℝ) * (|s.im| + 3))) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    rw [ne_eq, dirichletEulerTail_eq_zero_iff_of_re_pos χ B (by linarith)]
    exact hst.1 hcond hs
  · have hL := one_lt_log_char_arg (q := q) s.im
    have hdiv : 1 / (2700 * Real.log ((q : ℝ) * (|s.im| + 3))) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    rw [ne_eq, dirichletEulerTail_eq_zero_iff_of_re_pos χ B (by linarith)]
    exact hst.2.1 hs

/-- Unconditional `GRH60b` off-real real-character Stechkin zero-free transfer (`1/15000`). -/
theorem dirichletEulerTail_ne_zero_real_stechkin_off_real_15000 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) (B : ℕ)
    {s : ℂ} (ht_ne : s.im ≠ 0)
    (hs : 1 - 1 / (15000 * Real.log ((q : ℝ) * (|s.im| + 3))) ≤ s.re) :
    dirichletEulerTail χ B s ≠ 0 := by
  have hL := one_lt_log_char_arg (q := q) s.im
  have hdiv : 1 / (15000 * Real.log ((q : ℝ) * (|s.im| + 3))) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  rw [ne_eq, dirichletEulerTail_eq_zero_iff_of_re_pos χ B (by linarith)]
  exact dirichletL_real_stechkin_zero_free_off_real_15000 hχ2 hχ ht_ne hs

-- ============================================================================
-- SECTION 4: NON-VACUOUS CONRAD-STYLE `GRH` & `#085` DISK BRIDGES (`χ ≠ 1`)
-- ============================================================================

/-- **Non-Vacuous Conrad-Style GRH Bridge (`Re(s) > 1/2`):**
    If `L_{>B}(s, χ) → 1` on `Re(s) > 1/2` for a non-principal `χ ≠ 1`, then `L(s, χ) ≠ 0` on `Re(s) > 1/2`. -/
theorem dirichletL_ne_zero_of_dirichletEulerTailGRHContract {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hcon : DirichletEulerTailGRHContract χ)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hz
  have ht0 : Filter.Tendsto (fun B : ℕ => dirichletEulerTail χ B s) Filter.atTop (nhds 0) := by
    have hconst0 : (fun B : ℕ => dirichletEulerTail χ B s) = fun _ => (0 : ℂ) := by
      ext B; unfold dirichletEulerTail; rw [hz, mul_zero]
    rw [hconst0]; exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique (hcon.2 s hs) ht0)

/-- **`#085` Unit-Disk GRH Bridge (`‖u‖ < 1`):** -/
theorem dirichletL_ne_zero_of_dirichletEulerTailUnitDiskGRHContract {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hcon : DirichletEulerTailUnitDiskGRHContract χ)
    {u : ℂ} (hu : ‖u‖ < 1) :
    DirichletCharacter.LFunction χ (1 / (1 - u)) ≠ 0 := by
  intro hz
  have ht0 : Filter.Tendsto (fun B : ℕ => dirichletEulerTail χ B (1 / (1 - u)))
      Filter.atTop (nhds 0) := by
    have hconst0 : (fun B : ℕ => dirichletEulerTail χ B (1 / (1 - u))) = fun _ => (0 : ℂ) := by
      ext B; unfold dirichletEulerTail; rw [hz, mul_zero]
    rw [hconst0]; exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique (hcon.2 u hu) ht0)

/-- **Exact `#085` Möbius Equivalence (`Re(s) > 1/2 ↔ ‖u‖ < 1`):** -/
theorem dirichletEulerTailGRHContract_iff_unitDisk {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    DirichletEulerTailGRHContract χ ↔ DirichletEulerTailUnitDiskGRHContract χ := by
  constructor
  · rintro ⟨hχ, hs⟩
    refine ⟨hχ, fun u hu => ?_⟩
    have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
    exact hs (1 / (1 - u)) ((unitDisk_re_gt_half_iff hu1).mp hu)
  · rintro ⟨hχ, hu⟩
    refine ⟨hχ, fun s hs => ?_⟩
    obtain ⟨hmob_norm, _, hmob_inv⟩ := mobius_halfplane_to_unitDisk hs
    simpa only [hmob_inv] using hu (1 - 1 / s) hmob_norm

end

end

end ExactFlickerTheorem.RiemannHypothesis.Research.DirichletEulerTailGRHBridge
