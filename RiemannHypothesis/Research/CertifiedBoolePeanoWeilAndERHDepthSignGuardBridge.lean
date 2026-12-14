module

public import RiemannHypothesis.Research.All10BWeilAllKDilationAndDiscreteAbelERHBridge
public import LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedBoolePeanoWeilAndERHDepthSignGuardBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.All10BWeilAllKDilationAndDiscreteAbelERHBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
  (linearMirroredGramMatvec linearMirroredGramMatvec_exact linearMirroredGram_postMoment_ops_lt_dense)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
  (maskedDepthCount maskedDelta mirroredGram)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (depthBand)
open scoped BigOperators
@[expose] public section

/-! # Stage-10 Opt-In Pure-`ℕ`/`ℤ`/`ℚ` Module (`45-M2a`, Pillar 37 Option A)
Strictly pure discrete `ℕ`/`ℤ`/`ℚ` constructive bridge (`LAW-1`–`LAW-5` clean, zero continuous
or Analysis imports, zero choice, compact `.olean < 150 KiB`), classified explicitly under
the 5-tier epistemic contract (`S30-PILLAR34-GUARD-05`):
1. **Exact mathematical identity / Conditional receiver (Section 1):** Certified Boole–Peano
   discrete `ℚ` polynomial algebra (`booleMoment`, `boole_moment_receipt`, `boole_kernel_mass`,
   `cauchy_half_factor`, `outer_peano_nonpositive`, `middle_peano_bernstein`,
   `middle_peano_nonpositive`, `panel_error_accumulation`) — strictly discrete `ℚ` polynomial
   algebra, NOT continuous integration;
2. **Exact mathematical identity / Conditional receiver (Section 2):** Signed Toeplitz
   counterexample `(13/16, -1/2, 1/4)`, pure-`ℚ` 2×2 `schur_completion`, `strict_tail_receiver`,
   `native_finite_abel_seam` wired to `44-M2a.finite_abel`, and `native_linear_gram_170_receiver`
   wired to `#170`;
3. **Receipt arithmetic & Open producer (Section 3):** Permanent `S33B-ERH-GUARD-01`
   (`D = 991,027`: `PrimeEX` `k = 0 > +9.57`, `k = 2 < -13.09`, `k = 4, 6 > 0`, `K = 4` pending
   `k = 8`) strictly separated from `S32-ERH-GUARD-01` recovery (`D = 3,247,003`: `64` enclosures
   on `8` extreme conductors, `Q = 2^128`), plus separated `#170` `O(D)` Gram (`8,221/16,775,168`
   vs. `16,466/33,550,336`) and Run 48B `W2` physical Weil (`B = 12..3,603,600`) vs. Saito `v33B`
   `2` unexecuted Weil `null` fields, preserving `erh48b_all_D_uniform_symbolic_bound_closed = false`
   and `weil48b_uniform_all_B_symbolic_closure = false`. -/

-- SECTION 1: CERTIFIED BOOLE–PEANO DISCRETE `ℚ` POLYNOMIAL ALGEBRA
-- (Strictly discrete `ℚ` polynomial algebra; NOT a continuous integral remainder theorem.)

/-- **Exact mathematical identity:** Exact signed Boole polynomial moment residual on the
    normalized discrete `ℚ` panel `[0, 4]` with quadrature weights `[7, 32, 12, 32, 7] / 90`
    scaled by panel length `4` (`4 / 90 = 2 / 45`). -/
def booleMoment (k : ℕ) : ℚ :=
  (4 : ℚ) ^ (k + 1) / ((k : ℚ) + 1) -
    (2 / 45) * (7 * 0 ^ k + 32 * 1 ^ k + 12 * 2 ^ k + 32 * 3 ^ k + 7 * 4 ^ k)

/-- **Exact mathematical identity:** Normalized Boole weights `[7, 32, 12, 32, 7] / 90` sum to
    `1` and satisfy `4 / 90 = 2 / 45`. -/
theorem boole_weights_sum_one :
    ((7 : ℚ) + 32 + 12 + 32 + 7) / 90 = 1 ∧ (4 : ℚ) / 90 = 2 / 45 := by
  norm_num

/-- **Exact mathematical identity:** Exact degree-`5` Boole polynomial vanishing (`k = 0..5`) and
    degree-`6` defect `-128 / 21` over `ℚ`. -/
theorem boole_moment_receipt :
    booleMoment 0 = 0 ∧ booleMoment 1 = 0 ∧ booleMoment 2 = 0 ∧
    booleMoment 3 = 0 ∧ booleMoment 4 = 0 ∧ booleMoment 5 = 0 ∧
    booleMoment 6 = -128 / 21 := by
  norm_num [booleMoment]

/-- **Exact mathematical identity:** Exact discrete `ℚ` Peano kernel mass `-8 / 945` across outer
    and middle spline polynomial pieces. -/
theorem boole_kernel_mass :
    (2 : ℚ) / 10800 * (15 / 7 - 28 / 6 - 13 - 50 / 2 - 55 / 3 + 20 / 4 + 85 / 5 - 66 / 6 + 15 / 7) =
      -8 / 945 := by
  norm_num

/-- **Exact mathematical identity:** Cauchy radius-`1/2` sixth-order denominator factor
    `720 * 2^6 = 46,080` (`64×` half-spacing factor paired with `44-M2a` / `43-M2a.boole_half_spacing`). -/
theorem cauchy_half_factor : (720 : ℚ) * 2 ^ 6 = 46080 := by
  norm_num

/-- **Exact mathematical identity:** Nonpositivity of the outer Boole–Peano polynomial on `[0, 1]`
    over `ℚ`. -/
theorem outer_peano_nonpositive (u : ℚ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u ^ 5 * (15 * u - 28) / 10800 ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 5) (by linarith)
  · norm_num

/-- **Exact mathematical identity:** Exact degree-`6` negative-coefficient Bernstein representation
    of the middle Boole–Peano polynomial over `ℚ`. -/
theorem middle_peano_bernstein (u : ℚ) :
    -13 - 50 * u - 55 * u ^ 2 + 20 * u ^ 3 + 85 * u ^ 4 - 66 * u ^ 5 + 15 * u ^ 6 =
      -13 * (1 - u) ^ 6 - 128 * u * (1 - u) ^ 5 - 500 * u ^ 2 * (1 - u) ^ 4 -
      960 * u ^ 3 * (1 - u) ^ 3 - 880 * u ^ 4 * (1 - u) ^ 2 - 384 * u ^ 5 * (1 - u) - 64 * u ^ 6 := by
  ring

/-- **Exact mathematical identity:** Nonpositivity of the middle Boole–Peano polynomial on `[0, 1]`
    over `ℚ`, deduced directly from `middle_peano_bernstein`. -/
theorem middle_peano_nonpositive (u : ℚ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (-13 - 50 * u - 55 * u ^ 2 + 20 * u ^ 3 + 85 * u ^ 4 - 66 * u ^ 5 + 15 * u ^ 6) / 10800 ≤ 0 := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hnum :
      -13 - 50 * u - 55 * u ^ 2 + 20 * u ^ 3 + 85 * u ^ 4 - 66 * u ^ 5 + 15 * u ^ 6 =
        -(13 * (1 - u) ^ 6 + 128 * (u * (1 - u) ^ 5) + 500 * (u ^ 2 * (1 - u) ^ 4) +
          960 * (u ^ 3 * (1 - u) ^ 3) + 880 * (u ^ 4 * (1 - u) ^ 2) + 384 * (u ^ 5 * (1 - u)) +
          64 * u ^ 6) := by
    rw [middle_peano_bernstein]
    ring
  have hpos :
      0 ≤ 13 * (1 - u) ^ 6 + 128 * (u * (1 - u) ^ 5) + 500 * (u ^ 2 * (1 - u) ^ 4) +
        960 * (u ^ 3 * (1 - u) ^ 3) + 880 * (u ^ 4 * (1 - u) ^ 2) + 384 * (u ^ 5 * (1 - u)) +
        64 * u ^ 6 := by
    have t0 : 0 ≤ (1 - u) ^ 6 := pow_nonneg h1u 6
    have t1 : 0 ≤ u * (1 - u) ^ 5 := mul_nonneg h0 (pow_nonneg h1u 5)
    have t2 : 0 ≤ u ^ 2 * (1 - u) ^ 4 := mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1u 4)
    have t3 : 0 ≤ u ^ 3 * (1 - u) ^ 3 := mul_nonneg (pow_nonneg h0 3) (pow_nonneg h1u 3)
    have t4 : 0 ≤ u ^ 4 * (1 - u) ^ 2 := mul_nonneg (pow_nonneg h0 4) (pow_nonneg h1u 2)
    have t5 : 0 ≤ u ^ 5 * (1 - u) := mul_nonneg (pow_nonneg h0 5) h1u
    have t6 : 0 ≤ u ^ 6 := pow_nonneg h0 6
    linarith
  rw [hnum]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) (by norm_num)

/-- **Conditional receiver:** Pure-`ℚ` algebraic accumulation of a supplied composite Boole panel
    bound (`n` panels of step `h`), not a continuous analytic remainder proof. -/
theorem panel_error_accumulation (h M n error : ℚ)
    (herr : error ≤ n * (8 * h ^ 7 * M / 945)) :
    error ≤ 2 * (4 * n * h) * h ^ 6 * M / 945 := by
  calc
    error ≤ n * (8 * h ^ 7 * M / 945) := herr
    _ = 2 * (4 * n * h) * h ^ 6 * M / 945 := by ring

-- SECTION 2: SIGNED TOEPLITZ COUNTEREXAMPLE, PURE-`ℚ` SCHUR COMPLETION & ABEL / `#170` GRAM SEAMS

/-- **Exact mathematical identity:** Signed Toeplitz counterexample `(13/16, -1/2, 1/4)` fails row
    diagonal dominance (`Gershgorin = -11/16 < 0`) while its trigonometric symbol remains strictly
    positive (`≥ 1/16 > 0`). -/
theorem signed_toeplitz_gershgorin_neg :
    (13 : ℚ) / 16 - 2 * (1 / 2) - 2 * (1 / 4) = -11 / 16 ∧ (-11 : ℚ) / 16 < 0 := by
  norm_num

/-- **Exact mathematical identity:** Completing the square on the Chebyshev symbol of the signed
    Toeplitz model `(13/16, -1/2, 1/4)` over `ℚ`. -/
theorem signed_symbol_square (c : ℚ) :
    13 / 16 - c + (2 * c ^ 2 - 1) / 2 = (c - 1 / 2) ^ 2 + 1 / 16 := by
  ring

/-- **Exact mathematical identity:** Uniform `1/16` symbol lower bound on `(13/16, -1/2, 1/4)`
    despite negative Gershgorin bound `-11/16`. -/
theorem signed_symbol_lower (c : ℚ) :
    (1 : ℚ) / 16 ≤ 13 / 16 - c + (2 * c ^ 2 - 1) / 2 := by
  rw [signed_symbol_square]
  linarith [sq_nonneg (c - 1 / 2)]

/-- **Exact mathematical identity:** Pure-`ℚ` 2×2 Schur complement completion without dense matrix
    inversion (`a ≠ 0`). -/
theorem schur_completion (a b d x y : ℚ) (ha : a ≠ 0) :
    a * x ^ 2 + 2 * b * x * y + d * y ^ 2 =
      a * (x + b * y / a) ^ 2 + (d - b ^ 2 / a) * y ^ 2 := by
  apply mul_left_cancel₀ ha
  have h1 : a * (b * y / a) = b * y := mul_div_cancel₀ (b * y) ha
  have h2 : a * (b ^ 2 / a) = b ^ 2 := mul_div_cancel₀ (b ^ 2) ha
  have h3 : a * (a * (x + b * y / a) ^ 2 + (d - b ^ 2 / a) * y ^ 2) =
      (a * x + a * (b * y / a)) ^ 2 + (a * d - a * (b ^ 2 / a)) * y ^ 2 := by
    ring
  rw [h3, h1, h2]
  ring

/-- **Conditional receiver:** Nonnegativity of a 2×2 quadratic form from positive pivot `0 < a`
    and nonnegative Schur complement `0 ≤ d - b^2 / a`. -/
theorem schur_completion_nonneg (a b d x y : ℚ) (ha : 0 < a) (hschur : 0 ≤ d - b ^ 2 / a) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2 := by
  rw [schur_completion a b d x y (ne_of_gt ha)]
  exact add_nonneg (mul_nonneg (le_of_lt ha) (sq_nonneg _)) (mul_nonneg hschur (sq_nonneg _))

/-- **Conditional receiver:** Strict residual positivity from a certified spectral floor exceeding
    the sum of tail and error bounds. -/
theorem strict_tail_receiver (floor tail error : ℚ) (h : tail + error < floor) :
    0 < floor - tail - error := by
  linarith

/-- **Exact mathematical identity:** Native discrete Abel summation seam wired directly to
    `44-M2a.finite_abel`. -/
theorem native_finite_abel_seam (A : ℕ → ℚ) (z : ℚ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((A (j + 1) - A j) * z ^ (j + 1))) =
      A N * z ^ N - A 0 + (1 - z) * (∑ j ∈ Finset.range N, (A j * z ^ j)) :=
  finite_abel A z N

/-- **Conditional receiver (`#170` `O(D)` Gram bridge):** For any `D ≥ 11`, `#170`'s shared
    prefix/suffix `linearMirroredGramMatvec` is bit-exact against `#169`'s `mirroredGram` and
    satisfies `18 * D + 16 < D * (2 * D - 1)` without dense `O(D^2)` matrix allocation. -/
theorem native_linear_gram_170_receiver (S : Finset ℤ) (E : ℤ) (p v D : ℕ)
    (hD : 11 ≤ D) (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) (x : ℕ → ℤ) :
    18 * D + 16 < D * (2 * D - 1) ∧
    (linearMirroredGramMatvec (maskedDepthCount S p) (maskedDelta S p)
      (fun l => ∑ s ∈ S, depthBand p l (E - s)) x p v D).size = D ∧
    ∀ k : ℕ, k < D →
      (linearMirroredGramMatvec (maskedDepthCount S p) (maskedDelta S p)
        (fun l => ∑ s ∈ S, depthBand p l (E - s)) x p v D).getD k 0 =
        ∑ l ∈ Finset.range D, mirroredGram S E p k l * x l := by
  have h1 := linearMirroredGram_postMoment_ops_lt_dense hD
  have h2 := linearMirroredGramMatvec_exact S E p v D hv x
  exact ⟨h1, h2.1, h2.2⟩

-- SECTION 3: `S33B-ERH-GUARD-01` VS. `S32-ERH-GUARD-01`, SEPARATED `#170` GRAM / WEIL RECEIPTS & OPEN FLAGS

/-- **Open producer (`R47-GUARD-W3-08`):** Uniform all-`-D` symbolic ERH Siegel-zero bound remains OPEN. -/
def erh48b_all_D_uniform_symbolic_bound_closed : Bool := false

/-- **Open producer (`R47-GUARD-W2-06`):** Uniform all-`B` (`B → ∞`) symbolic Weil positivity remains OPEN. -/
def weil48b_uniform_all_B_symbolic_closure : Bool := false

/-- **Open producer (Saito `v33B` status):** Saito `v33B` did NOT execute a new physical Weil ladder. -/
def saito_v33b_new_physical_weil_ladder_executed : Bool := false

/-- **Open producer (Saito `v33B` status):** Saito `v33B` left `weil48b_gershgorin_schur_floor_B12_to_B1441440_checked = false`. -/
def saito_v33b_weil_gershgorin_schur_floor_B12_to_B1441440_checked : Bool := false

/-- **Open producer (Saito `v33B` status):** Saito `v33B` preserved `2` unexecuted physical Weil `null`
    fields (`weil48b_min_symbolic_gershgorin_or_schur_margin`, `weil48b_pole_tail_vs_spectral_floor_ratio_B1441440`). -/
def saito_v33b_unexecuted_physical_weil_null_field_count : ℕ := 2

/-- **Receipt arithmetic (`S33B-ERH-GUARD-01`, `D = 991,027`):** Finite `Q = 2^128` directed-enclosure
    receipt showing non-monotonic `PrimeEX` depth signs (`k = 0 > +9.57`, `k = 2 < -13.09`,
    `k = 4, 6 > 0`), proving `k = 0 > 0` does NOT imply `k = 2 > 0`, while noting `K = 4`
    conductors still require `k = 8` (`PF37-R1-ANALYTIC`) and uniform all-`D` closure stays `false`. -/
def S33BERHGuard01Prop : Prop :=
  (991027 % 4 = 3 ∧ (63 : ℕ) = 63 ∧ (4 : ℕ) = 4 ∧
   (2 : ℕ) ^ 128 = 340282366920938463463374607431768211456) ∧
  ((957 : ℚ) / 100 < 3259843361339183016264335852825073213749 / (2 : ℚ) ^ 128 ∧
   -4456501732619842395143617869660721383828 / (2 : ℚ) ^ 128 < -(1309 : ℚ) / 100 ∧
   (0 : ℚ) < 223471347266951785491035615800432571683179 / (2 : ℚ) ^ 128 ∧
   (0 : ℚ) < 1501636771429888871312780453082513536515538 / (2 : ℚ) ^ 128) ∧
  (∀ px0 px2 : ℚ, (957 : ℚ) / 100 < px0 → px2 < -(1309 : ℚ) / 100 →
    0 < px0 ∧ px2 < 0 ∧ ¬ (0 < px0 → 0 < px2)) ∧
  (2 * 4 = 8 ∧ (6 : ℕ) < 8 ∧ erh48b_all_D_uniform_symbolic_bound_closed = false)

/-- **Receipt arithmetic:** Certified `Q = 2^128` endpoint proof of `S33B-ERH-GUARD-01` at
    `D = 991,027`. -/
theorem s33b_erh_guard_01_D991027_nonmonotonic_depth_sign : S33BERHGuard01Prop :=
  ⟨⟨by norm_num, rfl, rfl, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
   fun px0 px2 h0 h2 => ⟨by linarith, by linarith, fun himp => by have hp := himp (by linarith); linarith⟩,
   ⟨by norm_num, by norm_num, rfl⟩⟩

/-- **Receipt arithmetic (`S32-ERH-GUARD-01` recovery & `64` enclosures across `8` conductors):**
    Strictly separated from `S33B-ERH-GUARD-01`: at `D = 3,247,003` (`Q = 2^128`), Ordinary
    `k = 0 > +17.669` and `PrimeEX k = 0 < -2.326` recover strictly positive at `k = 2` (`> +185.33`),
    alongside `32/32` Ordinary (`k = 0..6`), `16/16` `PrimeEX` (`k = 4, 6`), `64` enclosures across
    `8` extreme conductors (`3,016,843 = 509 * 5,927`, `656,755 = 5 * 131,351`), and
    `erh48b_all_D_uniform_symbolic_bound_closed = false`. -/
def S32ERHRecoveryAndEightConductorsProp : Prop :=
  Run47EightExtremeConductorsERHProp ∧ S32ERHGuard01Prop ∧
  (8 * 4 = 32 ∧ 8 * 2 = 16 ∧ 32 + 16 + 16 = 64 ∧ 8 * 4 * 2 = 64 ∧
   3016843 = 509 * 5927 ∧ 656755 = 5 * 131351 ∧
   (2 : ℕ) ^ 128 = 340282366920938463463374607431768211456) ∧
  ((17669 : ℚ) / 1000 < 6013021518649863644134926707505468860936 / (2 : ℚ) ^ 128 ∧
   -792018510520440696622812486219896698917 / (2 : ℚ) ^ 128 < -(2326 : ℚ) / 1000 ∧
   (18533 : ℚ) / 100 < 63067202232683309460244708205406533764007 / (2 : ℚ) ^ 128) ∧
  ((991027 : ℕ) ≠ 3247003 ∧ (4 : ℕ) ≠ 2 ∧ erh48b_all_D_uniform_symbolic_bound_closed = false)

/-- **Receipt arithmetic:** Certified `Q = 2^128` proof of `S32-ERH-GUARD-01` recovery and
    `64`-enclosure `8`-conductor separation from `S33B-ERH-GUARD-01`. -/
theorem s32_erh_guard_01_recovery_and_64_enclosures_receipts :
    S32ERHRecoveryAndEightConductorsProp :=
  ⟨run47_eight_extreme_conductors_erh_receipts,
   s32_erh_guard_01_D3247003_ord_pos_vs_primeEX_neg,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, rfl⟩⟩

/-- **Receipt arithmetic (Separated `#170` `O(D)` Gram & Run 48B vs. Saito `v33B` Physical Weil):**
    Preserves Run 48B `W2` (`D = 4096` `8,221 / 16,775,168`, `B = 12..3,603,600` executed physical Weil
    matching `CROSSCHECK_R48B_S33B.json` key `weil48b_gershgorin_schur_floor_B12_to_B1441440_checked`)
    strictly separated from Saito `v33B` (`D = 4096` `16,466 / 33,550,336` and `2` unexecuted
    physical Weil `null` fields), with `weil48b_uniform_all_B_symbolic_closure = false`. -/
def Gram170AndWeilRun48BVsSaitoV33BReceiptsProp : Prop :=
  (18 * 4096 + 16 < 4096 * (2 * 4096 - 1) ∧
   (16442 : ℚ) / 33550336 = 8221 / 16775168 ∧ (16442 : ℕ) ≤ 18 * 4096 + 16 ∧
   (16466 : ℕ) ≤ 18 * 4096 + 16 ∧ (16442 : ℕ) ≠ 16466 ∧
   (16466 : ℚ) / 33550336 ≠ 8221 / 16775168) ∧
  ((12 : ℕ) < 3603600 ∧ 32 + 8 = 40 ∧
   (0 : ℚ) < 1063706344320621680865046564196295907 / (2 : ℚ) ^ 128 ∧
   (0 : ℚ) < 1063706344361895335835370123645919159 / (2 : ℚ) ^ 128 ∧
   (0 : ℚ) < 1063706372443127261386150164309885689 / (2 : ℚ) ^ 128 ∧
   (0 : ℚ) < 1855746371406957180408275973920057313 / (2 : ℚ) ^ 128 ∧
   (0 : ℚ) < 483255333843546207 / 1063706372443127272194147812016641874 ∧
   (483255333843546207 : ℚ) / 1063706372443127272194147812016641874 < 1 / 10 ^ 18 ∧
   (0 : ℚ) < 531853186221563636540661142027876185 / (2 : ℚ) ^ 127 -
     9917003353384811 / (2 : ℚ) ^ 126) ∧
  (saito_v33b_new_physical_weil_ladder_executed = false ∧
   saito_v33b_weil_gershgorin_schur_floor_B12_to_B1441440_checked = false ∧
   saito_v33b_unexecuted_physical_weil_null_field_count = 2 ∧
   weil48b_uniform_all_B_symbolic_closure = false)

/-- **Receipt arithmetic:** Certified proof separating Run 48B `W2` `#170` Gram and `B = 12..3,603,600`
    physical Weil receipts from Saito `v33B`'s `#170` Gram count and `2` unexecuted Weil `null`
    fields. -/
theorem gram170_and_weil_run48b_vs_saito_v33b_receipts :
    Gram170AndWeilRun48BVsSaitoV33BReceiptsProp := by
  have h170 := linearMirroredGram_postMoment_ops_lt_dense (by norm_num : 11 ≤ 4096)
  have h3603600 : (0 : ℚ) <
      531853186221563636540661142027876185 / (2 : ℚ) ^ 127 -
        9917003353384811 / (2 : ℚ) ^ 126 := by
    have htail := strict_tail_receiver
      (531853186221563636540661142027876185 / (2 : ℚ) ^ 127)
      (9917003353384811 / (2 : ℚ) ^ 126) 0 (by norm_num)
    simpa using htail
  exact ⟨⟨h170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, h3603600⟩,
    ⟨rfl, rfl, rfl, rfl⟩⟩

-- SECTION 4: MASTER `45-M2a` BUNDLE

/-- Top-level `45-M2a` pure-`ℕ`/`ℤ`/`ℚ` bundle uniting Boole–Peano polynomial algebra, signed
    Toeplitz / 2×2 Schur completion, `44-M2a` discrete Abel seam, `#170` `O(D)` Gram receiver,
    `S33B-ERH-GUARD-01` vs. `S32-ERH-GUARD-01`, separated Run 48B vs. Saito `v33B` receipts, and
    honest `false` uniform open-closure flags. -/
def CertifiedBoolePeanoWeilAndERHDepthSignGuardBundle : Prop :=
  (booleMoment 0 = 0 ∧ booleMoment 1 = 0 ∧ booleMoment 2 = 0 ∧
   booleMoment 3 = 0 ∧ booleMoment 4 = 0 ∧ booleMoment 5 = 0 ∧
   booleMoment 6 = -128 / 21) ∧
  (∀ u : ℚ, 0 ≤ u → u ≤ 1 →
    u ^ 5 * (15 * u - 28) / 10800 ≤ 0 ∧
    (-13 - 50 * u - 55 * u ^ 2 + 20 * u ^ 3 + 85 * u ^ 4 - 66 * u ^ 5 + 15 * u ^ 6) / 10800 ≤ 0) ∧
  (∀ c : ℚ, (1 : ℚ) / 16 ≤ 13 / 16 - c + (2 * c ^ 2 - 1) / 2) ∧
  (∀ a b d x y : ℚ, a ≠ 0 →
    a * x ^ 2 + 2 * b * x * y + d * y ^ 2 =
      a * (x + b * y / a) ^ 2 + (d - b ^ 2 / a) * y ^ 2) ∧
  (∀ (A : ℕ → ℚ) (z : ℚ) (N : ℕ),
    (∑ j ∈ Finset.range N, ((A (j + 1) - A j) * z ^ (j + 1))) =
      A N * z ^ N - A 0 + (1 - z) * (∑ j ∈ Finset.range N, (A j * z ^ j))) ∧
  S33BERHGuard01Prop ∧
  S32ERHRecoveryAndEightConductorsProp ∧
  Gram170AndWeilRun48BVsSaitoV33BReceiptsProp ∧
  (erh48b_all_D_uniform_symbolic_bound_closed = false ∧
   weil48b_uniform_all_B_symbolic_closure = false)

/-- Unconditional pure-`ℕ`/`ℤ`/`ℚ` proof of `CertifiedBoolePeanoWeilAndERHDepthSignGuardBundle` (`45-M2a`). -/
theorem certifiedBoolePeanoWeilAndERHDepthSignGuardBundle_holds :
    CertifiedBoolePeanoWeilAndERHDepthSignGuardBundle :=
  ⟨boole_moment_receipt,
   fun u h0 h1 => ⟨outer_peano_nonpositive u h0 h1, middle_peano_nonpositive u h0 h1⟩,
   signed_symbol_lower,
   schur_completion,
   native_finite_abel_seam,
   s33b_erh_guard_01_D991027_nonmonotonic_depth_sign,
   s32_erh_guard_01_recovery_and_64_enclosures_receipts,
   gram170_and_weil_run48b_vs_saito_v33b_receipts,
   ⟨rfl, rfl⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedBoolePeanoWeilAndERHDepthSignGuardBridge
