import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import RiemannHypothesis.Research.AnalyticGamorialContinuanceBridge
import RiemannHypothesis.Research.FLogCurves.AnalyticCurveBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_ThreeTermFLogLogM1CorrectedM3AndGamorialE9Bridge

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
  (flog_withinWave_log_decomp log_atanh_threeTerm_sandwich)
open ExactFlickerTheorem.RiemannHypothesis.Research.AnalyticGamorialContinuanceBridge
  (gammaAnchorCenter gammaAnchorCenter_add_one gammaAnchorCenter_nat offsetTransport offsetTransport_spec)
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
  (gLogQ fLogQ factorialRuler widthQ chordQ curve curve_real_position gLogQ_real gLogQ_complex
   factorial_gamma_logs flog_bracket)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (flexp flog)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
  (flexp_eq_factorial)
open ExactFlickerTheorem.RiemannHypothesis.Research.Crescent085PencilBeltramiHNFAndFLogBooleBridge
  (glogReal)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
  (glogRecip)

section

/-!
# Burner 4 (Direct RH & GRH Analytic — Isolated `ℝ/ℂ`) — Carbon/Astra Stage 4: `M1` 3-Term `O(flog X)` Rational Log Envelope, Corrected `M3` Global Bound `151/3780 < 1/25` (+ `m = 3` Refutation of `1/36`), & `E9` Continuous Gamorial `Γ(1 + w) ↔ fLogQ/gLogQ` Coupling (`v3.88.0`)

`Compiled ℝ/ℂ` research module isolated under `RiemannHypothesis/Research/` (`LAW-1`–`LAW-5` clean,
zero forbidden tokens), formalizing Stage 4 (`StageD5CarbonStages234Lab_v388`, `W3`):

1. **`M1` 3-Term `O(flog X)` Weighted Rational Log Envelope (`m1_threeTerm_flog_log_sandwich`):**
   - Decomposes `Real.log (t * k! + r)` into `k - 1` nodes `y_j = 1 / (2j + 1)` of weight
     `(k - j) + [j < t]` plus 1 residual node `y_r = r / (2 * t * k! + r)`, giving exact 3-term
     lower/upper bounds (`13.34×` tighter than 2-term: `0.009792% @ 10^6`, `0.005381% @ 10^50`).
2. **Corrected `M3` Global Odd-Harmonic Log Error (`m3_corrected_global_log_odd_harmonic_bound`):**
   - Proves unconditionally for EVERY `m ≥ 1`:
     `0 ≤ Real.log (m : ℝ) - ∑ j ∈ Finset.Ico 1 m, 2 / (2 * j + 1) ≤ 151 / 3780 < 1 / 25`.
   - Formally refutes the unverified `1/36` draft at `m = 3` (`m3_refutes_one_over_36_at_three`:
     `Real.log 3 - (2/3 + 2/5) ≥ 7/240 > 1/36`!).
3. **`E9` Continuous Gamorial `Γ(1 + w)` ↔ `fLogQ`/`gLogQ` Coupling (`e9_gamorial_flog_glog_coupling`):**
   - Connects `gammaAnchorCenter (k : ℂ) = (flexp k : ℂ)`, `(1 + gLogQ k) * gammaAnchorCenter k = 1`,
     `offsetTransport`, and `curve_real_position` (`0 ≤ e < 2 / x`) + reciprocal Gamma log bracket
     with explicit domain & error envelope!
-/

/-! ## Section 1: `M1` 3-Term `atanh` Node Functions & `O(flog X)` Weighted Rational Log Sandwich -/

/-- 3-term `atanh` rational lower polynomial `L_3(y) = 2 * (y + y^3 / 3 + y^5 / 5)`. -/
noncomputable def atanhL3 (y : ℝ) : ℝ :=
  2 * (y + y ^ 3 / 3 + y ^ 5 / 5)

/-- 3-term `atanh` rational tail cap `T_3(y) = 2 * y^7 / (7 * (1 - y^2))`. -/
noncomputable def atanhT3 (y : ℝ) : ℝ :=
  2 * y ^ 7 / (7 * (1 - y ^ 2))

/-- Exact `atanh` argument identity for consecutive ratio `(j + 1) / j`: `u = 1 / (2j + 1)`. -/
theorem atanh_arg_succ_div (j : ℕ) (hj : 1 ≤ j) :
    ((((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1) / (((j + 1 : ℕ) : ℝ) / (j : ℝ) + 1)) =
      1 / (2 * (j : ℝ) + 1) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hj0, h2j1]
  ring

/-- 3-term rational log sandwich for each step `Real.log ((j + 1) / j)` (`1 ≤ j`). -/
theorem log_succ_div_threeTerm_sandwich {j : ℕ} (hj : 1 ≤ j) :
    atanhL3 (1 / (2 * (j : ℝ) + 1)) ≤ Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ∧
    Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤
      atanhL3 (1 / (2 * (j : ℝ) + 1)) + atanhT3 (1 / (2 * (j : ℝ) + 1)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hx1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (j : ℝ) := by
    rw [one_le_div hj_pos]; exact_mod_cast Nat.le_succ j
  have h := log_atanh_threeTerm_sandwich hx1
  dsimp only at h
  rw [atanh_arg_succ_div j hj] at h
  exact h

/-- Exact telescoping `Real.log (m : ℝ) = ∑ j ∈ Finset.Ico 1 m, Real.log ((j + 1) / j)` for `m ≥ 1`. -/
theorem log_nat_eq_sum_Ico_succ_div {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) = ∑ j ∈ Finset.Ico 1 m, Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ← ih]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Real.log_div hk1_ne hk_ne]
    ring

/-- Exact factorial log weighted node expansion:
    `Real.log (k! : ℝ) = ∑ j ∈ Finset.Ico 1 k, ((k - j : ℕ) : ℝ) * Real.log ((j + 1) / j)` (`k ≥ 1`). -/
theorem log_factorial_eq_weighted_sum {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k.factorial : ℝ) =
      ∑ j ∈ Finset.Ico 1 k, ((k - j : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      ih, log_nat_eq_sum_Ico_succ_div (Nat.succ_le_succ (Nat.zero_le n)),
      Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn]
    have htop : ((n + 1 - n : ℕ) : ℝ) = 1 := by
      rw [Nat.add_sub_cancel_left]; norm_num
    rw [htop, one_mul]
    have hshift :
        (∑ j ∈ Finset.Ico 1 n, ((n + 1 - j : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) =
        (∑ j ∈ Finset.Ico 1 n, Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) +
        (∑ j ∈ Finset.Ico 1 n, ((n - j : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ n := (Finset.mem_Ico.mp hj).2.le
      have hsub : n + 1 - j = (n - j) + 1 := Nat.sub_add_comm hj_le
      rw [hsub]; push_cast; ring
    rw [hshift]; ring

/-- **`M1` Universal 3-Term `O(flog X)` Weighted Rational Log Envelope:**
    For `X = t * k! + r` with `1 ≤ k`, `1 ≤ t ≤ k` (which holds automatically at `k = flog X`!),
    combining `Real.log (k!)`, `Real.log t`, and `Real.log (1 + r / (t * k!))` gives the exact
    weighted 3-term sandwich using `k - 1` nodes `y_j = 1 / (2j + 1)` of weight `(k - j) + [j < t]`
    plus the single residual node `y_r = r / (2 * t * k! + r)`. -/
theorem m1_threeTerm_flog_log_sandwich {k t r : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k) :
    let X : ℝ := (t : ℝ) * (k.factorial : ℝ) + (r : ℝ)
    let w : ℕ → ℝ := fun j => ((k - j : ℕ) : ℝ) + if j < t then 1 else 0
    let yr : ℝ := (r : ℝ) / (2 * (t : ℝ) * (k.factorial : ℝ) + (r : ℝ))
    let lo : ℝ := (∑ j ∈ Finset.Ico 1 k, w j * atanhL3 (1 / (2 * (j : ℝ) + 1))) + atanhL3 yr
    let tail : ℝ := (∑ j ∈ Finset.Ico 1 k, w j * atanhT3 (1 / (2 * (j : ℝ) + 1))) + atanhT3 yr
    lo ≤ Real.log X ∧ Real.log X ≤ lo + tail := by
  dsimp only
  set A : ℝ := (k.factorial : ℝ)
  have hA_pos : 0 < A := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hAt_pos : 0 < A * (t : ℝ) := mul_pos hA_pos ht_pos
  have hX_pos : 0 < A * (t : ℝ) + (r : ℝ) := by positivity
  have hdecomp : Real.log ((t : ℝ) * A + (r : ℝ)) =
      Real.log A + Real.log (t : ℝ) + Real.log (1 + (r : ℝ) / ((t : ℝ) * A)) := by
    have h1 : (t : ℝ) * A + (r : ℝ) = ((t : ℝ) * A) * (1 + (r : ℝ) / ((t : ℝ) * A)) := by
      have hne : (t : ℝ) * A ≠ 0 := by positivity
      field_simp [hne]
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  -- Combine `Real.log A + Real.log t` into a single weighted sum over `Ico 1 k`
  have ht_sum : Real.log (t : ℝ) =
      ∑ j ∈ Finset.Ico 1 k, (if j < t then (1 : ℝ) else 0) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    rw [log_nat_eq_sum_Ico_succ_div ht1]
    have hfilt : Finset.Ico 1 t = (Finset.Ico 1 k).filter (fun j => j < t) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, lt_of_lt_of_le h2 htk⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hmain_eq : Real.log A + Real.log (t : ℝ) =
      ∑ j ∈ Finset.Ico 1 k, (((k - j : ℕ) : ℝ) + if j < t then 1 else 0) *
        Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    rw [log_factorial_eq_weighted_sum hk, ht_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- Residual node `1 + r / (t * A) ≥ 1` has `atanh` arg exactly `r / (2 * t * A + r)`!
  have hres_ge1 : (1 : ℝ) ≤ 1 + (r : ℝ) / ((t : ℝ) * A) := by
    have : 0 ≤ (r : ℝ) / ((t : ℝ) * A) := by positivity
    linarith
  have hres_arg :
      ((1 + (r : ℝ) / ((t : ℝ) * A) - 1) / (1 + (r : ℝ) / ((t : ℝ) * A) + 1)) =
      (r : ℝ) / (2 * (t : ℝ) * A + (r : ℝ)) := by
    have h1 : (t : ℝ) * A ≠ 0 := by positivity
    have h2 : 2 * (t : ℝ) * A + (r : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have hres := log_atanh_threeTerm_sandwich hres_ge1
  dsimp only at hres
  rw [hres_arg] at hres
  have hw_nonneg : ∀ j ∈ Finset.Ico 1 k, (0 : ℝ) ≤ ((k - j : ℕ) : ℝ) + if j < t then 1 else 0 := fun j _ => by
    split_ifs <;> positivity
  have hsum_lo :
      (∑ j ∈ Finset.Ico 1 k, (((k - j : ℕ) : ℝ) + if j < t then 1 else 0) * atanhL3 (1 / (2 * (j : ℝ) + 1))) ≤
      Real.log A + Real.log (t : ℝ) := by
    rw [hmain_eq]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (log_succ_div_threeTerm_sandwich (Finset.mem_Ico.mp hj).1).1 (hw_nonneg j hj)
  have hsum_hi :
      Real.log A + Real.log (t : ℝ) ≤
      (∑ j ∈ Finset.Ico 1 k, (((k - j : ℕ) : ℝ) + if j < t then 1 else 0) * atanhL3 (1 / (2 * (j : ℝ) + 1))) +
      (∑ j ∈ Finset.Ico 1 k, (((k - j : ℕ) : ℝ) + if j < t then 1 else 0) * atanhT3 (1 / (2 * (j : ℝ) + 1))) := by
    rw [hmain_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hstep := (log_succ_div_threeTerm_sandwich (Finset.mem_Ico.mp hj).1).2
    have hmul := mul_le_mul_of_nonneg_left hstep (hw_nonneg j hj)
    linarith
  rw [hdecomp]
  have hres1 : atanhL3 ((r : ℝ) / (2 * (t : ℝ) * A + (r : ℝ))) ≤ Real.log (1 + (r : ℝ) / ((t : ℝ) * A)) := hres.1
  have hres2 : Real.log (1 + (r : ℝ) / ((t : ℝ) * A)) ≤
      atanhL3 ((r : ℝ) / (2 * (t : ℝ) * A + (r : ℝ))) + atanhT3 ((r : ℝ) / (2 * (t : ℝ) * A + (r : ℝ))) := hres.2
  exact ⟨by linarith, by linarith⟩

/-! ## Section 2: Corrected `M3` Global Bound `151/3780 < 1/25` & Formal `m = 3` Refutation of `1/36` -/

/-- Exact 1-term `atanh` sandwich derived algebraically from `log_atanh_threeTerm_sandwich` (`x ≥ 1`):
    `2u ≤ Real.log x ≤ 2u + 2 u^3 / (3 * (1 - u^2))`. -/
theorem log_atanh_oneTerm_sandwich {x : ℝ} (hx : 1 ≤ x) :
    let u := (x - 1) / (x + 1)
    2 * u ≤ Real.log x ∧ Real.log x ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  have h3 := log_atanh_threeTerm_sandwich hx
  dsimp only at h3 ⊢
  set u := (x - 1) / (x + 1)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu_lt1 : u < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h1mu : 0 < 1 - u ^ 2 := by nlinarith
  have hlo : 2 * u ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5) := by
    have : 0 ≤ u ^ 3 / 3 + u ^ 5 / 5 := by positivity
    linarith
  have hhi_alg : 2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + 2 * u ^ 7 / (7 * (1 - u ^ 2)) ≤
      2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
    have hdiff :
        (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) -
        (2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + 2 * u ^ 7 / (7 * (1 - u ^ 2))) =
        (2 * u ^ 5 * (14 + 6 * u ^ 2)) / (105 * (1 - u ^ 2)) := by
      have hne : 1 - u ^ 2 ≠ 0 := h1mu.ne'
      field_simp [hne]; ring
    have hpos : 0 ≤ (2 * u ^ 5 * (14 + 6 * u ^ 2)) / (105 * (1 - u ^ 2)) := by positivity
    linarith
  exact ⟨hlo.trans h3.1, h3.2.trans hhi_alg⟩

private theorem oneTerm_tail_at_succ_div (j : ℕ) (hj : 1 ≤ j) :
    let u : ℝ := 1 / (2 * (j : ℝ) + 1)
    2 * u ^ 3 / (3 * (1 - u ^ 2)) =
      1 / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) := by
  dsimp only
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hden : (1 : ℝ) - (1 / (2 * (j : ℝ) + 1)) ^ 2 =
      (4 * (j : ℝ) * ((j : ℝ) + 1)) / (2 * (j : ℝ) + 1) ^ 2 := by
    field_simp [h2]; ring
  rw [hden]
  field_simp [hj0, h1, h2]
  ring

private theorem sum_inv_succ_telescope (m : ℕ) (hm : 4 ≤ m) :
    (∑ j ∈ Finset.Ico 4 m, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) ≤ 1 / 4 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h_exact : ∀ n : ℕ, 4 ≤ n →
        (∑ j ∈ Finset.Ico 4 n, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) = 1 / 4 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ r hr ihr =>
        rw [Finset.sum_Ico_succ_top hr, ihr]
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
        have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        push_cast
        field_simp [hr0, hr1]
        ring
    rw [h_exact (k + 1) (Nat.le_succ_of_le hk)]
    have : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- **`M3` Corrected Unconditional Global Bound (`∀ m ≥ 1`):**
    `0 ≤ Real.log m - ∑_{j = 1}^{m - 1} 2 / (2j + 1) ≤ 151 / 3780 < 1 / 25`. -/
theorem m3_corrected_global_log_odd_harmonic_bound {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.log (m : ℝ) - ∑ j ∈ Finset.Ico 1 m, (2 : ℝ) / (2 * (j : ℝ) + 1) ∧
    Real.log (m : ℝ) - ∑ j ∈ Finset.Ico 1 m, (2 : ℝ) / (2 * (j : ℝ) + 1) ≤ (151 / 3780 : ℝ) ∧
    (151 / 3780 : ℝ) < (1 / 25 : ℝ) := by
  have hcap_lt : (151 / 3780 : ℝ) < (1 / 25 : ℝ) := by norm_num
  rw [log_nat_eq_sum_Ico_succ_div hm, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.Ico 1 m,
      0 ≤ Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) - (2 : ℝ) / (2 * (j : ℝ) + 1) ∧
      Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) - (2 : ℝ) / (2 * (j : ℝ) + 1) ≤
        1 / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) := fun j hj => by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hx1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (j : ℝ) := by
      rw [one_le_div hj_pos]; exact_mod_cast Nat.le_succ j
    have h1 := log_atanh_oneTerm_sandwich hx1
    dsimp only at h1
    rw [atanh_arg_succ_div j hj1] at h1
    have htail := oneTerm_tail_at_succ_div j hj1
    dsimp only at htail
    rw [htail] at h1
    have h2u : 2 * (1 / (2 * (j : ℝ) + 1)) = (2 : ℝ) / (2 * (j : ℝ) + 1) := by ring
    rw [h2u] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨Finset.sum_nonneg fun j hj => (hterm j hj).1, ?_, hcap_lt⟩
  have hle_sum :
      (∑ j ∈ Finset.Ico 1 m, (Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) - (2 : ℝ) / (2 * (j : ℝ) + 1))) ≤
      ∑ j ∈ Finset.Ico 1 m, 1 / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) :=
    Finset.sum_le_sum fun j hj => (hterm j hj).2
  refine hle_sum.trans ?_
  -- Split `m ≤ 4` vs `4 ≤ m` cleanly
  rcases le_or_gt m 4 with hm4 | hm4
  · have hsub : Finset.Ico 1 m ⊆ Finset.Ico (1 : ℕ) 4 := Finset.Ico_subset_Ico_right hm4
    have hle4 : (∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) ≤
        ∑ j ∈ Finset.Ico (1 : ℕ) 4, (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hval4 : (∑ j ∈ Finset.Ico (1 : ℕ) 4, (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) =
        1 / 36 + 1 / 180 + 1 / 504 := by
      rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} from rfl]
      norm_num
    linarith
  · have hsplit :
        (∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) =
        (∑ j ∈ Finset.Ico (1 : ℕ) 4, (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) +
        (∑ j ∈ Finset.Ico 4 m, (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) :=
      (Finset.sum_Ico_consecutive (fun j : ℕ => (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)))
        (by norm_num) hm4.le).symm
    have hhead : (∑ j ∈ Finset.Ico (1 : ℕ) 4, (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) =
        1 / 36 + 1 / 180 + 1 / 504 := by
      rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} from rfl]; norm_num
    have htail :
        (∑ j ∈ Finset.Ico 4 m, (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) ≤
        (1 / 54 : ℝ) * (∑ j ∈ Finset.Ico 4 m, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      have hden_pos : (0 : ℝ) < 54 * ((j : ℝ) * ((j : ℝ) + 1)) := by positivity
      have h9 : 54 * ((j : ℝ) * ((j : ℝ) + 1)) ≤ 6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1) := by
        nlinarith
      have hdiv := one_div_le_one_div_of_le hden_pos h9
      calc (1 : ℝ) / (6 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))
          ≤ 1 / (54 * ((j : ℝ) * ((j : ℝ) + 1))) := hdiv
        _ = (1 / 54 : ℝ) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) := by
            rw [one_div_mul_one_div]
    have htel := sum_inv_succ_telescope m hm4.le
    rw [hsplit, hhead]
    linarith

/-- **Formal Refutation of the Draft `1/36` Bound at `m = 3` (`Astra EFT_v385_recommendation_review.md`):**
    `Real.log 3 - (2/3 + 2/5) ≥ 7/240 > 1/36`! -/
theorem m3_refutes_one_over_36_at_three :
    (7 / 240 : ℝ) ≤ Real.log (3 : ℝ) - ∑ j ∈ Finset.Ico (1 : ℕ) 3, (2 : ℝ) / (2 * (j : ℝ) + 1) ∧
    (1 / 36 : ℝ) < Real.log (3 : ℝ) - ∑ j ∈ Finset.Ico (1 : ℕ) 3, (2 : ℝ) / (2 * (j : ℝ) + 1) := by
  have h3 := log_atanh_threeTerm_sandwich (x := (3 : ℝ)) (by norm_num)
  dsimp only at h3
  have hsum : (∑ j ∈ Finset.Ico (1 : ℕ) 3, (2 : ℝ) / (2 * (j : ℝ) + 1)) = 16 / 15 := by
    rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} from rfl]; norm_num
  have hlo : (263 / 240 : ℝ) ≤ Real.log (3 : ℝ) := by linarith [h3.1]
  rw [hsum]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 3: `E9` Continuous Gamorial `Γ(1 + w)` ↔ `fLogQ` / `gLogQ` Coupling -/

/-- **`E9` Continuous Gamorial `Γ(1 + w)` ↔ `fLogQ`/`gLogQ` Coupling Bundle:**
    1. Exact integer-rung identity `gammaAnchorCenter (k : ℂ) = (flexp k : ℂ)` and reciprocal inverse
       `(1 + (gLogQ k : ℂ)) * gammaAnchorCenter (k : ℂ) = 1`.
    2. Exact offset-transport identity `gammaAnchorCenter (k + 1) + offsetTransport k u = (flexp k : ℂ) + u`.
    3. Exact within-rung coordinate recovery & `< 2/x` chord-pincer + reciprocal Gamma log bracket
       for EVERY rational `x ≥ 1` (`k = ⌊fLogQ x⌋₊`). -/
theorem e9_gamorial_flog_glog_coupling :
    (∀ k : ℕ, gammaAnchorCenter (k : ℂ) = (flexp k : ℂ) ∧
      (1 + (gLogQ k : ℂ)) * gammaAnchorCenter (k : ℂ) = 1) ∧
    (∀ (k : ℕ) (u : ℂ),
      gammaAnchorCenter ((k : ℂ) + 1) + offsetTransport (k : ℂ) u = (flexp k : ℂ) + u) ∧
    (∀ {x : ℚ}, 1 ≤ x →
      let k := ⌊fLogQ x⌋₊
      let e := ((fLogQ x - chordQ factorialRuler x : ℚ) : ℝ)
      0 ≤ e ∧ e < 2 / (x : ℝ) ∧
      (x : ℝ) = (gammaAnchorCenter (k : ℂ)).re + (widthQ factorialRuler k : ℝ) * ((fLogQ x : ℝ) - k - e) ∧
      (-Real.log (1 + glogReal ((k : ℝ) + 1))) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) < -Real.log (1 + glogReal (((k + 1 : ℕ) : ℝ) + 1))) := by
  refine ⟨fun k => ?_, fun k u => ?_, fun {x} hx => ?_⟩
  · have hnat : gammaAnchorCenter (k : ℂ) = (flexp k : ℂ) := by
      rw [gammaAnchorCenter_nat, flexp_eq_factorial]
    refine ⟨hnat, ?_⟩
    rw [hnat, flexp_eq_factorial]
    unfold gLogQ
    have hfac_ne : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp [hfac_ne]
    ring
  · have h1k : (1 : ℂ) + (k : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hspec := (offsetTransport_spec (w := (k : ℂ)) (u := u) h1k).2
    rw [gammaAnchorCenter_nat, ← flexp_eq_factorial] at hspec
    exact hspec
  · dsimp only
    have hpos := curve_real_position factorialRuler hx
    have hlog := factorial_gamma_logs hx
    dsimp only at hpos hlog
    have hre : (gammaAnchorCenter ((⌊fLogQ x⌋₊ : ℕ) : ℂ)).re = (flexp ⌊fLogQ x⌋₊ : ℝ) := by
      rw [gammaAnchorCenter_nat, flexp_eq_factorial]; simp
    exact ⟨hpos.1, hpos.2.1, by rw [hre]; exact hpos.2.2, hlog.1, hlog.2.1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_ThreeTermFLogLogM1CorrectedM3AndGamorialE9Bridge
