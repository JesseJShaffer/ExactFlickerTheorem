module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import TwinPrimes.Research.TwinPhiBetaSuperSolutionAndTier1ClosureBridge
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge

@[expose] public section

open scoped BigOperators
open TwinPhiBetaSuperSolutionAndTier1ClosureBridge
open TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge

/-!
# Twin Primes BBGKY 1-Step Transition, Linear-Limit `#049` Closure, Mod-35 Extinction & `w_orth` Repulsion Bridge

Pure discrete natural-number and rational bridge module (`v3.29.0`):
1. Exact 1-step BBGKY `N_3 -> +(6 / (p - 2)) * N_4` identity, exact `+2 * M * eps` cancellation
   in `tau_obs`, and exact linear lag-2 evolution recurrence (`TWIN-GUARD-BBGKY-01`);
2. Exact time-reversal weighted Cauchy-Schwarz, conditional variance-splitting identity, and
   unconditional `#049` linear-limit closure (`tau_lin <= R - 1 < 1`);
3. Exact `63 / 125` Mod-35 (`Mod-5 x Mod-7`) 4-point triple extinction on `{1..5}^3` plus
   all-scale open-slot soundness;
4. Exact `16-M3` `w_orth` lag-1 repulsion (`-4 / q^2 < 0` for all prime `q >= 5`) and 4-point
   CRT conditional negative association (`R_q^cond = 1 - 4 / (q - 6)^2 < 1` for `q >= 11`).
-/

-- SECTION 1: EXACT 1-STEP BBGKY N_3 -> +(6/(p-2)) N_4 & LINEAR LAG-2 EVOLUTION

/-- Centered 3-gap tilted moment `N_3 = E[(X_0 - M) X_1 (X_2 - M)] = E_3 - 2 M E_2 + M^3`. -/
def bbgkyN3 (M E2 E3 : ℚ) : ℚ := E3 - 2 * M * E2 + M ^ 2 * M
/-- Centered 4-gap tilted moment `N_4 = E[(X_0 - M) X_1 X_2 (X_3 - M)] = E_4 - 2 M E_3 + M^2 E_2`. -/
def bbgkyN4 (M E2 E3 E4 : ℚ) : ℚ := E4 - 2 * M * E3 + M ^ 2 * E2
/-- Main-order 1-step `p`-thinning 1-gap MGF `((p - 4) M + 2 E_2) / (p - 2)`. -/
def bbgkyMainM (p M E2 : ℚ) : ℚ := ((p - 4) * M + 2 * E2) / (p - 2)
/-- Main-order 1-step `p`-thinning 2-gap MGF `((p - 6) E_2 + 4 E_3) / (p - 2)`. -/
def bbgkyMainE2 (p E2 E3 : ℚ) : ℚ := ((p - 6) * E2 + 4 * E3) / (p - 2)
/-- Main-order 1-step `p`-thinning 3-gap MGF `((p - 8) E_3 + 6 E_4) / (p - 2)`. -/
def bbgkyMainE3 (p E3 E4 : ℚ) : ℚ := ((p - 8) * E3 + 6 * E4) / (p - 2)
/-- Exact span-remainder contribution `T_span` in `N_3' = N_{3,main} + T_span`. -/
def bbgkySpanRemN3 (M_main C1_main rem1 rem2 rem3 : ℚ) : ℚ :=
  rem3 - 2 * M_main * rem2 + (M_main ^ 2 - 2 * C1_main) * rem1 -
    2 * rem1 * rem2 + 3 * M_main * rem1 ^ 2 + rem1 ^ 3

/-- **Exact 1-Step BBGKY `N_3 -> +(6 / (p - 2)) * N_4` & `+2 * M * eps` Cancellation (`TWIN-GUARD-BBGKY-01`):** -/
theorem bbgky_N3_one_step_opens_N4_and_cancels_2Meps (p M E2 E3 E4 rem1 rem2 rem3 : ℚ) :
    let pm2 := p - 2; let eps := 2 / pm2; let C1 := E2 - M ^ 2; let Δ1 := E2 - M
    let N3 := bbgkyN3 M E2 E3; let N4 := bbgkyN4 M E2 E3 E4
    let M_main := bbgkyMainM p M E2; let E2_main := bbgkyMainE2 p E2 E3
    let E3_main := bbgkyMainE3 p E3 E4; let C1_main := E2_main - M_main ^ 2
    let M' := M_main + rem1; let E2' := E2_main + rem2; let E3' := E3_main + rem3
    let N3' := bbgkyN3 M' E2' E3'; let spanN3 := bbgkySpanRemN3 M_main C1_main rem1 rem2 rem3
    (pm2 ≠ 0 →
      M_main = M + eps * Δ1 ∧ E2_main = E2 + 2 * eps * (E3 - E2) ∧
      E3_main = E3 + 3 * eps * (E4 - E3) ∧ Δ1 = M * (M - 1) + C1) ∧
    (pm2 ≠ 0 →
      N3' - N3 =
        (2 * (2 * M - 3) / pm2) * N3 + (6 / pm2) * N4 - (4 / pm2) * C1 ^ 2 -
        (4 / pm2 ^ 2) * (M * Δ1 ^ 2 + 4 * Δ1 * ((M - 1) * C1 + N3)) +
        (8 / pm2 ^ 3) * Δ1 ^ 3 + spanN3) ∧
    (pm2 ≠ 0 → M - 1 ≠ 0 → M' - 1 ≠ 0 →
      let τ := N3 / (M - 1) ^ 2; let τ4 := N4 / (M - 1) ^ 2; let β := C1 / (M - 1) ^ 2
      N3' / (M' - 1) ^ 2 - τ =
        ((M - 1) ^ 2 * (-(6 / pm2) * τ - (4 / pm2) * β * (M - 1) * τ +
            (6 / pm2) * τ4 - (4 / pm2) * β ^ 2 * (M - 1) ^ 2) -
          (4 / pm2 ^ 2) * ((M + τ) * Δ1 ^ 2 + 4 * Δ1 * ((M - 1) * C1 + N3)) +
          (8 / pm2 ^ 3) * Δ1 ^ 3 +
          spanN3 - τ * (2 * (M_main - 1) * rem1 + rem1 ^ 2)) / (M' - 1) ^ 2) := by
  dsimp only
  have hM : p - 2 ≠ 0 → bbgkyMainM p M E2 = M + 2 / (p - 2) * (E2 - M) := fun h => by
    unfold bbgkyMainM; field_simp [h]; ring
  have hN3 : p - 2 ≠ 0 →
      bbgkyN3 (bbgkyMainM p M E2 + rem1) (bbgkyMainE2 p E2 E3 + rem2)
          (bbgkyMainE3 p E3 E4 + rem3) - bbgkyN3 M E2 E3 =
        (2 * (2 * M - 3) / (p - 2)) * bbgkyN3 M E2 E3 + (6 / (p - 2)) * bbgkyN4 M E2 E3 E4 -
        (4 / (p - 2)) * (E2 - M ^ 2) ^ 2 -
        (4 / (p - 2) ^ 2) * (M * (E2 - M) ^ 2 +
          4 * (E2 - M) * ((M - 1) * (E2 - M ^ 2) + bbgkyN3 M E2 E3)) +
        (8 / (p - 2) ^ 3) * (E2 - M) ^ 3 +
        bbgkySpanRemN3 (bbgkyMainM p M E2) (bbgkyMainE2 p E2 E3 - bbgkyMainM p M E2 ^ 2)
          rem1 rem2 rem3 := fun h => by
    unfold bbgkyN3 bbgkyN4 bbgkyMainM bbgkyMainE2 bbgkyMainE3 bbgkySpanRemN3; field_simp [h]; ring
  refine ⟨fun h => ⟨hM h, by unfold bbgkyMainE2; field_simp [h]; ring,
    by unfold bbgkyMainE3; field_simp [h]; ring, by ring⟩, hN3, fun hpm2 hM1 hM1' => ?_⟩
  set M_m := bbgkyMainM p M E2; set N3v := bbgkyN3 M E2 E3; set N4v := bbgkyN4 M E2 E3 E4
  set N3v' := bbgkyN3 (M_m + rem1) (bbgkyMainE2 p E2 E3 + rem2) (bbgkyMainE3 p E3 E4 + rem3)
  set sp := bbgkySpanRemN3 M_m (bbgkyMainE2 p E2 E3 - M_m ^ 2) rem1 rem2 rem3
  have hsq1 : (M - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hM1
  have hsq2 : (M_m + rem1 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hM1'
  rw [show N3v' / (M_m + rem1 - 1) ^ 2 - N3v / (M - 1) ^ 2 =
    (N3v' - (N3v / (M - 1) ^ 2) * (M_m + rem1 - 1) ^ 2) / (M_m + rem1 - 1) ^ 2 by field_simp [hsq2]]
  congr 1
  rw [show N3v' = N3v + (N3v' - N3v) by ring, hN3 hpm2, hM hpm2]
  field_simp [hpm2, hM1, hsq1]; ring

/-- **Exact 1-Step Linear Lag-2 Evolution Identity (`B1` `0/1` Pure-`ℚ`):** -/
theorem linear_lag2_evolution_identity (p μ Cov2 Cov3 rem_lin : ℚ) :
    let pm2 := p - 2; let S2 := Cov2 + μ ^ 2; let S3 := Cov3 + μ ^ 2
    let μ' := (p / pm2) * μ; let S2' := ((p - 4) * S2 + 6 * S3) / pm2 + rem_lin
    let Cov2' := S2' - μ' ^ 2
    (pm2 ≠ 0 →
      Cov2' = (1 - 2 / pm2) * Cov2 + (6 / pm2) * Cov3 - (4 / pm2 ^ 2) * μ ^ 2 + rem_lin) ∧
    (p ≠ 0 → pm2 ≠ 0 → μ ≠ 0 →
      Cov2' / μ' ^ 2 =
        ((pm2 * (p - 4)) / p ^ 2) * (Cov2 / μ ^ 2) + ((6 * pm2) / p ^ 2) * (Cov3 / μ ^ 2) -
        4 / p ^ 2 + (pm2 / p) ^ 2 * (rem_lin / μ ^ 2)) := by
  dsimp only
  refine ⟨fun hpm2 => by field_simp [hpm2]; ring, fun hp0 hpm2 hμ0 => ?_⟩
  have hμ' : (p / (p - 2) * μ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (div_ne_zero hp0 hpm2) hμ0)
  field_simp [hp0, hpm2, hμ0, hμ']; ring

-- SECTION 2: TIME-REVERSAL CS, CONDITIONAL VARIANCE SPLITTING & #049 LINEAR CLOSURE

private theorem sum_range_add_mod {n : ℕ} (hn : 0 < n) (k : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.range n, f ((i + k) % n) = ∑ i ∈ Finset.range n, f i := by
  refine Finset.sum_nbij' (fun i => (i + k) % n) (fun j => (j + (n - k % n)) % n)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hn))
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hn))
    (fun i hi => ?_) (fun j hj => ?_) (fun _ _ => rfl)
  · have hsub := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt k hn)); have hdiv := Nat.div_add_mod k n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i + k + (n - k % n) = i + (k / n + 1) * n by linarith,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  · have hsub := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt k hn)); have hdiv := Nat.div_add_mod k n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j + (n - k % n) + k = j + (k / n + 1) * n by linarith,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]

/-- **Time-Reversal Weighted Cauchy-Schwarz Identity & Bound (Pure `ℚ`):** -/
theorem time_reversal_weighted_cauchy_schwarz
    {α : Type*} (I : Finset α) (X₀ X₁ X₂ : α → ℚ) (M : ℚ)
    (hrev1 : ∑ i ∈ I, X₀ i * X₁ i = ∑ i ∈ I, X₂ i * X₁ i)
    (hrev2 : ∑ i ∈ I, X₀ i ^ 2 * X₁ i = ∑ i ∈ I, X₂ i ^ 2 * X₁ i) :
    (∑ i ∈ I, (X₀ i - M) ^ 2 * X₁ i - ∑ i ∈ I, (X₀ i - M) * X₁ i * (X₂ i - M) =
      (1 / 2 : ℚ) * ∑ i ∈ I, X₁ i * (X₀ i - X₂ i) ^ 2) ∧
    ((∀ i ∈ I, 0 ≤ X₁ i) →
      ∑ i ∈ I, (X₀ i - M) * X₁ i * (X₂ i - M) ≤ ∑ i ∈ I, (X₀ i - M) ^ 2 * X₁ i) := by
  have hmarg : ∑ i ∈ I, (X₀ i - M) ^ 2 * X₁ i = ∑ i ∈ I, (X₂ i - M) ^ 2 * X₁ i := by
    have hexp : ∀ f : α → ℚ, ∑ i ∈ I, (f i - M) ^ 2 * X₁ i =
        (∑ i ∈ I, f i ^ 2 * X₁ i) - 2 * M * (∑ i ∈ I, f i * X₁ i) +
        M ^ 2 * (∑ i ∈ I, X₁ i) := fun f => by
      rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ I,
          (f i - M) ^ 2 * X₁ i = f i ^ 2 * X₁ i - 2 * M * (f i * X₁ i) + M ^ 2 * X₁ i),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp X₀, hexp X₂, hrev1, hrev2]
  have hdiff : ∑ i ∈ I, X₁ i * (X₀ i - X₂ i) ^ 2 =
      2 * (∑ i ∈ I, (X₀ i - M) ^ 2 * X₁ i - ∑ i ∈ I, (X₀ i - M) * X₁ i * (X₂ i - M)) := by
    rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ I, X₁ i * (X₀ i - X₂ i) ^ 2 =
        (X₀ i - M) ^ 2 * X₁ i + (X₂ i - M) ^ 2 * X₁ i - 2 * ((X₀ i - M) * X₁ i * (X₂ i - M))),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hmarg]; ring
  refine ⟨by linarith, fun hnn => ?_⟩
  have hsum_nn : 0 ≤ ∑ i ∈ I, X₁ i * (X₀ i - X₂ i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hnn i hi) (sq_nonneg _)
  linarith

/-- **Exact Conditional Variance-Splitting Identity (Pure `ℚ`):** -/
theorem conditional_variance_splitting_exact
    {α β : Type*} (B : Finset β) (fiber : β → Finset α)
    (X₀ X₁ X₂ : α → ℚ) (w : β → ℚ) (m : ℚ → ℚ) (M : ℚ)
    (hw : ∀ b ∈ B, ∀ i ∈ fiber b, X₁ i = w b)
    (hm₀ : ∀ b ∈ B, ∑ i ∈ fiber b, (X₀ i - m (w b)) = 0)
    (hm₂ : ∀ b ∈ B, ∑ i ∈ fiber b, (X₂ i - m (w b)) = 0) :
    (∑ b ∈ B, ∑ i ∈ fiber b, X₁ i * (X₀ i - M) * (X₂ i - M) =
      (∑ b ∈ B, ∑ i ∈ fiber b, X₁ i * (X₀ i - m (X₁ i)) * (X₂ i - m (X₁ i))) +
      (∑ b ∈ B, ∑ i ∈ fiber b, X₁ i * (m (X₁ i) - M) ^ 2)) ∧
    ((∀ b ∈ B, 0 ≤ w b) → 0 ≤ ∑ b ∈ B, ∑ i ∈ fiber b, X₁ i * (m (X₁ i) - M) ^ 2) := by
  have hfiber : ∀ b ∈ B, ∑ i ∈ fiber b, X₁ i * (X₀ i - M) * (X₂ i - M) =
      (∑ i ∈ fiber b, X₁ i * (X₀ i - m (X₁ i)) * (X₂ i - m (X₁ i))) +
      (∑ i ∈ fiber b, X₁ i * (m (X₁ i) - M) ^ 2) := fun b hb => by
    have hpt : ∀ i ∈ fiber b, X₁ i * (X₀ i - M) * (X₂ i - M) =
        X₁ i * (X₀ i - m (X₁ i)) * (X₂ i - m (X₁ i)) + X₁ i * (m (X₁ i) - M) ^ 2 +
        (w b * (m (w b) - M)) * (X₀ i - m (w b)) + (w b * (m (w b) - M)) * (X₂ i - m (w b)) :=
      fun i hi => by rw [hw b hb i hi]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm₀ b hb, hm₂ b hb]; ring
  refine ⟨by rw [Finset.sum_congr rfl hfiber, Finset.sum_add_distrib], fun hw_nn =>
    Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun i hi => by
      rw [hw b hb i hi]; exact mul_nonneg (hw_nn b hb) (sq_nonneg _)⟩

/-- **Unconditional `#049` Linear-Limit Closure (`tau_lin <= R - 1 < 1`):**
    Wired directly to `burau049_rational_deficit_cascade_R` (`R_n < 2`). -/
theorem linear_limit_tau_obs_le_R_sub_one_lt_one {n : ℕ} (hn : 0 < n) (d : ℕ → ℚ) :
    let μ : ℚ := (∑ i ∈ Finset.range n, d i) / (n : ℚ)
    let R : ℚ := ((∑ i ∈ Finset.range n, d i ^ 2) / (n : ℚ)) / μ ^ 2
    let τ_lin : ℚ :=
      ((∑ i ∈ Finset.range n, (d i - μ) * (d ((i + 2) % n) - μ)) / (n : ℚ)) / μ ^ 2
    (0 < μ → τ_lin ≤ R - 1) ∧ (0 < μ → R < 2 → τ_lin < 1) ∧
    (∀ p R_prev α : ℚ, 0 < μ → 5 ≤ p → α ≤ 1 → R_prev < 2 →
      R = deficitCascadeStepR p R_prev α → τ_lin ≤ R - 1 ∧ τ_lin < 1) := by
  dsimp only
  set μ : ℚ := (∑ i ∈ Finset.range n, d i) / (n : ℚ)
  set R : ℚ := ((∑ i ∈ Finset.range n, d i ^ 2) / (n : ℚ)) / μ ^ 2
  set τ_lin : ℚ := ((∑ i ∈ Finset.range n, (d i - μ) * (d ((i + 2) % n) - μ)) / (n : ℚ)) / μ ^ 2
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hle : 0 < μ → τ_lin ≤ R - 1 := fun hμ => by
    have hrev1 : ∑ i ∈ Finset.range n, d i * (1 : ℚ) =
        ∑ i ∈ Finset.range n, d ((i + 2) % n) * (1 : ℚ) := by
      simp only [mul_one]; exact (sum_range_add_mod hn 2 d).symm
    have hrev2 : ∑ i ∈ Finset.range n, d i ^ 2 * (1 : ℚ) =
        ∑ i ∈ Finset.range n, d ((i + 2) % n) ^ 2 * (1 : ℚ) := by
      simp only [mul_one]; exact (sum_range_add_mod hn 2 (fun i => d i ^ 2)).symm
    have hcs := (time_reversal_weighted_cauchy_schwarz (Finset.range n) d (fun _ => 1)
      (fun i => d ((i + 2) % n)) μ hrev1 hrev2).2 (fun _ _ => by norm_num)
    simp only [mul_one] at hcs
    have hsum_d : ∑ i ∈ Finset.range n, d i = (n : ℚ) * μ := by
      dsimp only [μ]; field_simp [ne_of_gt hn_pos]
    have hvar : ∑ i ∈ Finset.range n, (d i - μ) ^ 2 =
        (∑ i ∈ Finset.range n, d i ^ 2) - (n : ℚ) * μ ^ 2 := by
      rw [Finset.sum_congr rfl (fun _ _ => by ring : ∀ i ∈ Finset.range n,
          (d i - μ) ^ 2 = d i ^ 2 - 2 * μ * d i + μ ^ 2),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_d]; ring
    have hstep := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hcs (le_of_lt hn_pos)) (le_of_lt (sq_pos_of_pos hμ))
    have hrhs : ((∑ i ∈ Finset.range n, (d i - μ) ^ 2) / (n : ℚ)) / μ ^ 2 = R - 1 := by
      rw [hvar]; dsimp only [R]; field_simp [ne_of_gt hn_pos, ne_of_gt hμ]
    linarith
  refine ⟨hle, fun hμ hR2 => by linarith [hle hμ], fun p R_prev α hμ hp5 hα hRprev hReq => ?_⟩
  have hR2 : R < 2 := hReq ▸ (burau049_rational_deficit_cascade_R p R_prev α).2 hp5 hα hRprev
  exact ⟨hle hμ, by linarith [hle hμ]⟩

-- SECTION 3: 63 / 125 MOD-35 4-POINT TRIPLE EXTINCTION ON {1..5}^3

/-- Mod-5 hard-core forbidden adjacent gap pairs `{(1, 1), (1, 3), (3, 1)}`. -/
def isMod5HardCoreForbiddenPair (a b : ℕ) : Bool :=
  (a == 1 && b == 1) || (a == 1 && b == 3) || (a == 3 && b == 1)
/-- Computable Mod-5 4-point triple admissibility on open residues `{0, 2, 3}`. -/
def isMod5TripleAdmissible (d0 d1 d2 : ℕ) : Bool := pat5Ok [d0, d0 + d1, d0 + d1 + d2]
/-- Computable Mod-7 4-point triple admissibility on open residues `{0, 2, 3, 4, 5}`. -/
def isMod7TripleAdmissible (d0 d1 d2 : ℕ) : Bool := pat7Ok [d0, d0 + d1, d0 + d1 + d2]
/-- Joint Mod-35 (`Mod-5 x Mod-7`) 4-point triple admissibility. -/
def isMod35TripleAdmissible (d0 d1 d2 : ℕ) : Bool :=
  isMod5TripleAdmissible d0 d1 d2 && isMod7TripleAdmissible d0 d1 d2
/-- Complete small-gap triple cube `{1, 2, 3, 4, 5}^3` (`125` triples). -/
def smallGapCube125 : List (ℕ × ℕ × ℕ) :=
  [1, 2, 3, 4, 5].flatMap fun d0 =>
    [1, 2, 3, 4, 5].flatMap fun d1 => [1, 2, 3, 4, 5].map fun d2 => (d0, d1, d2)

private theorem open5_of_mod5Open_shift {k o : ℕ} (h : mod5Open (k + o)) :
    openMod5Bool (k % 5 + o) = true := by
  have hb : openMod5Bool (k + o) = true := by
    unfold openMod5Bool mod5Open at *; rcases h with h | h | h <;> rw [h] <;> rfl
  have hc : (k + o) % 5 = (k % 5 + o) % 5 := by rw [Nat.add_mod k o 5, Nat.add_mod (k % 5) o 5, Nat.mod_mod]
  unfold openMod5Bool at hb ⊢; rwa [← hc]

private theorem open7_of_mod7Open_shift {k o : ℕ} (h : mod7Open (k + o)) :
    openMod7Bool (k % 7 + o) = true := by
  have hb : openMod7Bool (k + o) = true := by
    unfold openMod7Bool mod7Open at *; rcases h with h | h | h | h | h <;> rw [h] <;> rfl
  have hc : (k + o) % 7 = (k % 7 + o) % 7 := by rw [Nat.add_mod k o 7, Nat.add_mod (k % 7) o 7, Nat.mod_mod]
  unfold openMod7Bool at hb ⊢; rwa [← hc]

/-- **Exact `63 / 125` Mod-35 4-Point Triple Extinction & Universal Open-Slot Soundness:** -/
theorem mod35_four_point_triple_extinction_63_of_125 :
    smallGapCube125.length = 125 ∧
    (smallGapCube125.filter (fun t =>
      isMod5HardCoreForbiddenPair t.1 t.2.1 || isMod5HardCoreForbiddenPair t.2.1 t.2.2)).length = 25 ∧
    (smallGapCube125.filter (fun t =>
      !(isMod5HardCoreForbiddenPair t.1 t.2.1 || isMod5HardCoreForbiddenPair t.2.1 t.2.2) &&
      !isMod5TripleAdmissible t.1 t.2.1 t.2.2)).length = 35 ∧
    (smallGapCube125.filter (fun t =>
      isMod5TripleAdmissible t.1 t.2.1 t.2.2 &&
      !isMod7TripleAdmissible t.1 t.2.1 t.2.2)) = [(3, 3, 5), (3, 5, 3), (5, 3, 3)] ∧
    (smallGapCube125.filter (fun t => !isMod35TripleAdmissible t.1 t.2.1 t.2.2)).length = 63 ∧
    (smallGapCube125.filter (fun t => isMod35TripleAdmissible t.1 t.2.1 t.2.2)).length = 62 ∧
    (∀ k d0 d1 d2 : ℕ, isMod35TripleAdmissible d0 d1 d2 = false →
      ¬ ((mod5Open k ∧ mod5Open (k + d0) ∧ mod5Open (k + d0 + d1) ∧ mod5Open (k + d0 + d1 + d2)) ∧
         (mod7Open k ∧ mod7Open (k + d0) ∧ mod7Open (k + d0 + d1) ∧ mod7Open (k + d0 + d1 + d2)))) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k d0 d1 d2 hforb ⟨⟨h50, h51, h52, h53⟩, ⟨h70, h71, h72, h73⟩⟩ => ?_⟩
  have h5_all : allOpenBool openMod5Bool (k % 5) [d0, d0 + d1, d0 + d1 + d2] = true := by
    simp [allOpenBool, open5_of_mod5Open_shift h51,
      open5_of_mod5Open_shift (by rwa [← Nat.add_assoc] : mod5Open (k + (d0 + d1))),
      open5_of_mod5Open_shift (by rwa [← Nat.add_assoc, ← Nat.add_assoc] : mod5Open (k + (d0 + d1 + d2)))]
  have h7_all : allOpenBool openMod7Bool (k % 7) [d0, d0 + d1, d0 + d1 + d2] = true := by
    simp [allOpenBool, open7_of_mod7Open_shift h71,
      open7_of_mod7Open_shift (by rwa [← Nat.add_assoc] : mod7Open (k + (d0 + d1))),
      open7_of_mod7Open_shift (by rwa [← Nat.add_assoc, ← Nat.add_assoc] : mod7Open (k + (d0 + d1 + d2)))]
  have ht5 : isMod5TripleAdmissible d0 d1 d2 = true := by
    unfold isMod5TripleAdmissible pat5Ok; rcases h50 with h | h | h <;> rw [h] at h5_all <;> simp [h5_all]
  have ht7 : isMod7TripleAdmissible d0 d1 d2 = true := by
    unfold isMod7TripleAdmissible pat7Ok; rcases h70 with h | h | h | h | h <;> rw [h] at h7_all <;> simp [h7_all]
  unfold isMod35TripleAdmissible at hforb; rw [ht5, ht7] at hforb; cases hforb

-- SECTION 4: 16-M3 w_orth LAG-1 REPULSION (-4/q^2) & 4-POINT CRT NEGATIVE ASSOCIATION

/-- Twin-rail open-slot indicator modulo `q` excluding two strike residues `h_1, h_2`. -/
def openSlotInd (q h₁ h₂ k : ℕ) : ℚ := if k % q = h₁ ∨ k % q = h₂ then 0 else 1
/-- Mean density `(q - 2) / q` of `openSlotInd q h₁ h₂`. -/
def openSlotMean (q : ℕ) : ℚ := ((q : ℚ) - 2) / (q : ℚ)
/-- Rational `#056` / `16-M3` zero-DC orthogonal FTDM pulse `w_orth(q, k, r)`. -/
def wOrthQ (q k r : ℕ) : ℚ := if k % q = r % q then (q : ℚ) - 1 else -1
/-- Exact local CRT survival count on `Finset.range q` for an offset configuration `offs`. -/
def crtOpenCount (q h₁ h₂ : ℕ) (offs : Finset ℕ) : ℕ :=
  ((Finset.range q).filter (fun r => ∀ s ∈ offs, (r + s) % q ≠ h₁ ∧ (r + s) % q ≠ h₂)).card

private theorem add_mod_eq_iff_eq_sub_mod {q r s h : ℕ} (hr : r < q) (hs : s < q) (hh : h < q) :
    (r + s) % q = h ↔ r = (h + (q - s)) % q := by
  have hsub := Nat.sub_add_cancel (le_of_lt hs)
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show r + s + (q - s) = r + 1 * q by linarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show h + (q - s) + s = h + 1 * q by linarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]

private theorem add_mod_ne_self_of_lt {q h : ℕ} (d : ℕ) (hd0 : 0 < d) (hdq : d < q) (hh : h < q) :
    (h + d) % q ≠ h := fun heq => by
  by_cases hlt : h + d < q
  · rw [Nat.mod_eq_of_lt hlt] at heq; linarith
  · have hge := Nat.le_of_not_gt hlt; have hsub := Nat.sub_add_cancel hge
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by linarith)] at heq; linarith

private theorem mod_step_of_add_mod {q r s₁ s₂ h₁ h₂ : ℕ} (hlt : s₁ < s₂)
    (h1 : (r + s₁) % q = h₁) (h2 : (r + s₂) % q = h₂) : (h₁ + (s₂ - s₁)) % q = h₂ := by
  have hsub := Nat.sub_add_cancel (le_of_lt hlt)
  calc (h₁ + (s₂ - s₁)) % q = ((r + s₁) % q + (s₂ - s₁)) % q := by rw [h1]
    _ = (r + s₁ + (s₂ - s₁)) % q := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = (r + s₂) % q := by rw [show r + s₁ + (s₂ - s₁) = r + s₂ by linarith]
    _ = h₂ := h2

/-- **Twin Strike Residues Distinct, Non-Adjacent & Separated by `twinArcA q >= 2` (`q >= 5` Prime):** -/
theorem twin_strike_residues_distinct_and_nonadj {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) :
    let h₁ := twinShiftM q; let h₂ := q - twinShiftM q; let a_q := twinArcA q
    h₁ < q ∧ h₂ < q ∧ h₁ < h₂ ∧ h₁ ≠ h₂ % q ∧ 2 ≤ a_q ∧ a_q < q ∧
    (∀ d : ℕ, 0 < d → d < a_q → (h₁ + d) % q ≠ h₂ ∧ (h₂ + d) % q ≠ h₁) ∧
    (h₁ + 1) % q ≠ h₂ ∧ (h₂ + 1) % q ≠ h₁ := by
  dsimp only
  have hlaws := twin_arc_spans_exact_laws hq hq5
  have ha_eq := hlaws.1; have hab_sum := hlaws.2.1; have ha_pos := hlaws.2.2.1; have ha_lt_b := hlaws.2.2.2.1
  have hm_lt_q : twinShiftM q < q := by linarith
  have hsub_m := Nat.sub_add_cancel (le_of_lt hm_lt_q)
  have hh₂_lt : q - twinShiftM q < q := by linarith
  have hh₁_lt_h₂ : twinShiftM q < q - twinShiftM q := by linarith
  have hsep : ∀ d : ℕ, 0 < d → d < twinArcA q →
      (twinShiftM q + d) % q ≠ q - twinShiftM q ∧ (q - twinShiftM q + d) % q ≠ twinShiftM q := by
    intro d hd_pos hd_lt; refine ⟨?_, ?_⟩
    · have hlt : twinShiftM q + d < q - twinShiftM q := by linarith
      rw [Nat.mod_eq_of_lt (lt_trans hlt hh₂_lt)]; exact ne_of_lt hlt
    · by_cases hdm : d < twinShiftM q
      · rw [Nat.mod_eq_of_lt (by linarith : q - twinShiftM q + d < q)]; exact ne_of_gt (by linarith)
      · have hsub_d := Nat.sub_add_cancel (Nat.le_of_not_gt hdm)
        have hlt_rem : d - twinShiftM q < twinShiftM q := by linarith
        rw [show q - twinShiftM q + d = (d - twinShiftM q) + 1 * q by linarith,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_trans hlt_rem hm_lt_q)]
        exact ne_of_lt hlt_rem
  have h1 := hsep 1 (by norm_num) (by linarith)
  refine ⟨hm_lt_q, hh₂_lt, hh₁_lt_h₂, ?_, by linarith, by linarith, hsep, h1.1, h1.2⟩
  rw [Nat.mod_eq_of_lt hh₂_lt]; exact ne_of_lt hh₁_lt_h₂

/-- **Exact `16-M3` `w_orth` Lag-1 Covariance Identity (`-4 / q^2 < 0`):** -/
theorem w_orth_lag1_covariance_eq_neg_four_div_q_sq
    {q h₁ h₂ : ℕ} (hq : 5 ≤ q) (hh₁ : h₁ < q) (hh₂ : h₂ < q)
    (hne : h₁ ≠ h₂) (hna1 : (h₁ + 1) % q ≠ h₂) (hna2 : (h₂ + 1) % q ≠ h₁) :
    (∀ k : ℕ, openSlotInd q h₁ h₂ k - openSlotMean q =
      -(wOrthQ q k h₁ + wOrthQ q k h₂) / (q : ℚ)) ∧
    (∑ k ∈ Finset.range q, (wOrthQ q k h₁ + wOrthQ q k h₂) = 0) ∧
    ((1 / (q : ℚ)) * ∑ k ∈ Finset.range q,
      (openSlotInd q h₁ h₂ k - openSlotMean q) *
        (openSlotInd q h₁ h₂ (k + 1) - openSlotMean q) = -(4 : ℚ) / (q : ℚ) ^ 2) ∧
    ((1 / (q : ℚ)) * ∑ k ∈ Finset.range q,
      (openSlotInd q h₁ h₂ k - openSlotMean q) *
        (openSlotInd q h₁ h₂ (k + 1) - openSlotMean q) < 0) := by
  have hq_nat : 0 < q := by linarith
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_nat
  have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
  have hcomp : ∀ k : ℕ, openSlotInd q h₁ h₂ k - openSlotMean q =
      -(wOrthQ q k h₁ + wOrthQ q k h₂) / (q : ℚ) := fun k => by
    unfold openSlotInd openSlotMean wOrthQ; rw [Nat.mod_eq_of_lt hh₁, Nat.mod_eq_of_lt hh₂]
    by_cases h1 : k % q = h₁
    · simp only [h1, hne, true_or, ↓reduceIte]; field_simp [hq_ne]; ring
    · by_cases h2 : k % q = h₂
      · simp only [h2, hne.symm, or_true, ↓reduceIte]; field_simp [hq_ne]; ring
      · simp only [h1, h2, or_self, ↓reduceIte]; field_simp [hq_ne]; ring
  have hsum_ind : ∑ k ∈ Finset.range q, openSlotInd q h₁ h₂ k = (q : ℚ) - 2 := by
    have hpt : ∀ k ∈ Finset.range q, openSlotInd q h₁ h₂ k =
        1 - (if k = h₁ then (1 : ℚ) else 0) - (if k = h₂ then (1 : ℚ) else 0) := fun k hk => by
      unfold openSlotInd; rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
      by_cases h1 : k = h₁
      · subst h1; simp [hne]
      · by_cases h2 : k = h₂
        · subst h2; simp [hne.symm]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq' (Finset.range q) h₁, Finset.sum_ite_eq' (Finset.range q) h₂]
    simp only [Finset.mem_range.mpr hh₁, Finset.mem_range.mpr hh₂, ↓reduceIte]; ring
  have hsum_ind1 : ∑ k ∈ Finset.range q, openSlotInd q h₁ h₂ (k + 1) = (q : ℚ) - 2 := by
    have hmod : ∀ k ∈ Finset.range q,
        openSlotInd q h₁ h₂ (k + 1) = openSlotInd q h₁ h₂ ((k + 1) % q) := fun _ _ => by
      unfold openSlotInd; rw [Nat.mod_mod]
    rw [Finset.sum_congr rfl hmod, sum_range_add_mod hq_nat 1 (openSlotInd q h₁ h₂), hsum_ind]
  have hzero_dc : ∑ k ∈ Finset.range q, (wOrthQ q k h₁ + wOrthQ q k h₂) = 0 := by
    rw [Finset.sum_congr rfl (fun k _ => by rw [hcomp k]; field_simp [hq_ne] :
        ∀ k ∈ Finset.range q, wOrthQ q k h₁ + wOrthQ q k h₂ =
          -((q : ℚ) * (openSlotInd q h₁ h₂ k - openSlotMean q))),
      Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_ind,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold openSlotMean; field_simp [hq_ne]; ring
  set p₁ := (h₁ + (q - 1)) % q; set p₂ := (h₂ + (q - 1)) % q
  have hp₁_lt : p₁ < q := Nat.mod_lt _ hq_nat; have hp₂_lt : p₂ < q := Nat.mod_lt _ hq_nat
  have hp₁_succ : (p₁ + 1) % q = h₁ := (add_mod_eq_iff_eq_sub_mod hp₁_lt (by linarith) hh₁).mpr rfl
  have hp₂_succ : (p₂ + 1) % q = h₂ := (add_mod_eq_iff_eq_sub_mod hp₂_lt (by linarith) hh₂).mpr rfl
  have h1p1 : h₁ ≠ p₁ := fun hc => add_mod_ne_self_of_lt 1 (by norm_num) (by linarith) hh₁ (hc.symm ▸ hp₁_succ)
  have h2p2 : h₂ ≠ p₂ := fun hc => add_mod_ne_self_of_lt 1 (by norm_num) (by linarith) hh₂ (hc.symm ▸ hp₂_succ)
  have hp1p2 : p₁ ≠ p₂ := fun hc => hne (hp₁_succ.symm.trans (hc ▸ hp₂_succ))
  have h1p2 : h₁ ≠ p₂ := fun hc => hna1 (hc ▸ hp₂_succ)
  have h2p1 : h₂ ≠ p₁ := fun hc => hna2 (hc ▸ hp₁_succ)
  have hsum_prod : ∑ k ∈ Finset.range q, openSlotInd q h₁ h₂ k * openSlotInd q h₁ h₂ (k + 1) =
      (q : ℚ) - 4 := by
    have hpt : ∀ k ∈ Finset.range q, openSlotInd q h₁ h₂ k * openSlotInd q h₁ h₂ (k + 1) =
        1 - (if k = h₁ then (1 : ℚ) else 0) - (if k = h₂ then (1 : ℚ) else 0) -
            (if k = p₁ then (1 : ℚ) else 0) - (if k = p₂ then (1 : ℚ) else 0) := fun k hk => by
      have hk_lt := Finset.mem_range.mp hk; unfold openSlotInd
      simp only [Nat.mod_eq_of_lt hk_lt, add_mod_eq_iff_eq_sub_mod hk_lt (by linarith : 1 < q) hh₁,
        add_mod_eq_iff_eq_sub_mod hk_lt (by linarith : 1 < q) hh₂]
      change (if k = h₁ ∨ k = h₂ then (0 : ℚ) else 1) * (if k = p₁ ∨ k = p₂ then 0 else 1) = _
      by_cases c1 : k = h₁
      · subst c1; simp [hne, h1p1, h1p2]
      · by_cases c2 : k = h₂
        · subst c2; simp [hne.symm, h2p1, h2p2]
        · by_cases c3 : k = p₁
          · subst c3; simp [h1p1.symm, h2p1.symm, hp1p2]
          · by_cases c4 : k = p₂
            · subst c4; simp [h1p2.symm, h2p2.symm, hp1p2.symm]
            · simp [c1, c2, c3, c4]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq' (Finset.range q) h₁,
      Finset.sum_ite_eq' (Finset.range q) h₂, Finset.sum_ite_eq' (Finset.range q) p₁,
      Finset.sum_ite_eq' (Finset.range q) p₂]
    simp only [Finset.mem_range.mpr hh₁, Finset.mem_range.mpr hh₂,
      Finset.mem_range.mpr hp₁_lt, Finset.mem_range.mpr hp₂_lt, ↓reduceIte]; ring
  have hcov : (1 / (q : ℚ)) * ∑ k ∈ Finset.range q,
      (openSlotInd q h₁ h₂ k - openSlotMean q) *
        (openSlotInd q h₁ h₂ (k + 1) - openSlotMean q) = -(4 : ℚ) / (q : ℚ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun _ _ => by ring : ∀ k ∈ Finset.range q,
        (openSlotInd q h₁ h₂ k - openSlotMean q) * (openSlotInd q h₁ h₂ (k + 1) - openSlotMean q) =
          openSlotInd q h₁ h₂ k * openSlotInd q h₁ h₂ (k + 1) -
          openSlotMean q * openSlotInd q h₁ h₂ k - openSlotMean q * openSlotInd q h₁ h₂ (k + 1) +
          openSlotMean q ^ 2),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_prod, hsum_ind, hsum_ind1,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold openSlotMean; field_simp [hq_ne]; ring
  exact ⟨hcomp, hzero_dc, hcov, by rw [hcov]; exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hq_pos)⟩

private theorem crtOpenCount_eq_sub_two_mul_card
    {q h₁ h₂ a_q : ℕ} (hq : 0 < q) (hh₁ : h₁ < q) (hh₂ : h₂ < q)
    (hne : h₁ ≠ h₂) (ha_lt : a_q < q)
    (hsep : ∀ d : ℕ, 0 < d → d < a_q → (h₁ + d) % q ≠ h₂ ∧ (h₂ + d) % q ≠ h₁)
    (offs : Finset ℕ) (hoffs : ∀ s ∈ offs, s < a_q) :
    crtOpenCount q h₁ h₂ offs = q - 2 * offs.card := by
  set F₁ : Finset ℕ := offs.image (fun s => (h₁ + (q - s)) % q)
  set F₂ : Finset ℕ := offs.image (fun s => (h₂ + (q - s)) % q)
  have hsub_u : F₁ ∪ F₂ ⊆ Finset.range q := by
    intro r hr; rcases Finset.mem_union.mp hr with h1 | h2
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hfilt : (Finset.range q).filter (fun r => ∀ s ∈ offs, (r + s) % q ≠ h₁ ∧ (r + s) % q ≠ h₂) =
      Finset.range q \ (F₁ ∪ F₂) := by
    ext r; simp only [F₁, F₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hr, hall⟩ => ⟨hr, fun h => ?_⟩, fun ⟨hr, hnot⟩ => ⟨hr, fun s hs => ?_⟩⟩
    · have hr_lt := Finset.mem_range.mp hr
      rcases h with ⟨s, hs, hEq⟩ | ⟨s, hs, hEq⟩
      · exact (hall s hs).1 ((add_mod_eq_iff_eq_sub_mod hr_lt (lt_trans (hoffs s hs) ha_lt) hh₁).mpr hEq.symm)
      · exact (hall s hs).2 ((add_mod_eq_iff_eq_sub_mod hr_lt (lt_trans (hoffs s hs) ha_lt) hh₂).mpr hEq.symm)
    · have hr_lt := Finset.mem_range.mp hr; have hs_lt := lt_trans (hoffs s hs) ha_lt
      exact ⟨fun h1 => hnot (Or.inl ⟨s, hs, ((add_mod_eq_iff_eq_sub_mod hr_lt hs_lt hh₁).mp h1).symm⟩),
        fun h2 => hnot (Or.inr ⟨s, hs, ((add_mod_eq_iff_eq_sub_mod hr_lt hs_lt hh₂).mp h2).symm⟩)⟩
  have hinj : ∀ (h : ℕ), h < q → Set.InjOn (fun s => (h + (q - s)) % q) (offs : Set ℕ) := by
    intro h hh s₁ hs₁ s₂ hs₂ hEq
    set r := (h + (q - s₁)) % q; have hr_lt : r < q := Nat.mod_lt _ hq
    have hs₁_lt := lt_trans (hoffs s₁ hs₁) ha_lt; have hs₂_lt := lt_trans (hoffs s₂ hs₂) ha_lt
    have h1 := (add_mod_eq_iff_eq_sub_mod hr_lt hs₁_lt hh).mpr rfl
    have h2 := (add_mod_eq_iff_eq_sub_mod hr_lt hs₂_lt hh).mpr hEq
    rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
    · have := Nat.sub_add_cancel (le_of_lt hlt)
      exact (add_mod_ne_self_of_lt (s₂ - s₁) (by linarith) (by linarith) hh (mod_step_of_add_mod hlt h1 h2)).elim
    · exact heq
    · have := Nat.sub_add_cancel (le_of_lt hgt)
      exact (add_mod_ne_self_of_lt (s₁ - s₂) (by linarith) (by linarith) hh (mod_step_of_add_mod hgt h2 h1)).elim
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    obtain ⟨s₁, hs₁, hEq1⟩ := Finset.mem_image.mp hr1; obtain ⟨s₂, hs₂, hEq2⟩ := Finset.mem_image.mp hr2
    have hr_lt : r < q := hEq1 ▸ Nat.mod_lt _ hq
    have h1 := (add_mod_eq_iff_eq_sub_mod hr_lt (lt_trans (hoffs s₁ hs₁) ha_lt) hh₁).mpr hEq1.symm
    have h2 := (add_mod_eq_iff_eq_sub_mod hr_lt (lt_trans (hoffs s₂ hs₂) ha_lt) hh₂).mpr hEq2.symm
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have := Nat.sub_add_cancel (le_of_lt hlt); have := hoffs s₂ hs₂
      exact (hsep (s₂ - s₁) (by linarith) (by linarith)).1 (mod_step_of_add_mod hlt h1 h2)
    · exact hne (h1.symm.trans h2)
    · have := Nat.sub_add_cancel (le_of_lt hgt); have := hoffs s₁ hs₁
      exact (hsep (s₁ - s₂) (by linarith) (by linarith)).2 (mod_step_of_add_mod hgt h2 h1)
  unfold crtOpenCount
  rw [hfilt, Finset.card_sdiff_of_subset hsub_u, Finset.card_range,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn (hinj h₁ hh₁), Finset.card_image_of_injOn (hinj h₂ hh₂), two_mul]

/-- **Exact 4-Point CRT Conditional Negative Association (`R_q^cond = 1 - 4 / (q - 6)^2 < 1`):** -/
theorem crt_four_point_conditional_negative_association
    {q h₁ h₂ a_q s₁ s₂ s₃ : ℕ} (hq : 11 ≤ q) (hh₁ : h₁ < q) (hh₂ : h₂ < q)
    (hne : h₁ ≠ h₂) (ha_lt : a_q < q)
    (hsep : ∀ d : ℕ, 0 < d → d < a_q → (h₁ + d) % q ≠ h₂ ∧ (h₂ + d) % q ≠ h₁)
    (hs1 : 0 < s₁) (hs12 : s₁ < s₂) (hs23 : s₂ < s₃) (hs3 : s₃ < a_q) :
    let c2 := crtOpenCount q h₁ h₂ ({s₁, s₂} : Finset ℕ)
    let c3L := crtOpenCount q h₁ h₂ ({0, s₁, s₂} : Finset ℕ)
    let c3R := crtOpenCount q h₁ h₂ ({s₁, s₂, s₃} : Finset ℕ)
    let c4 := crtOpenCount q h₁ h₂ ({0, s₁, s₂, s₃} : Finset ℕ)
    (c2 = q - 4 ∧ c3L = q - 6 ∧ c3R = q - 6 ∧ c4 = q - 8) ∧
    (((c4 : ℚ) * (c2 : ℚ)) / ((c3L : ℚ) * (c3R : ℚ)) =
      (((q : ℚ) - 8) * ((q : ℚ) - 4)) / ((q : ℚ) - 6) ^ 2) ∧
    (((c4 : ℚ) * (c2 : ℚ)) / ((c3L : ℚ) * (c3R : ℚ)) = 1 - 4 / ((q : ℚ) - 6) ^ 2) ∧
    (((c4 : ℚ) * (c2 : ℚ)) / ((c3L : ℚ) * (c3R : ℚ)) < 1) := by
  dsimp only
  have hcnt := crtOpenCount_eq_sub_two_mul_card (by linarith : 0 < q) hh₁ hh₂ hne ha_lt hsep
  have hc_pair : ({s₁, s₂} : Finset ℕ).card = 2 := Finset.card_pair (ne_of_lt hs12)
  have hc_3L : ({0, s₁, s₂} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, hc_pair]; simp [ne_of_lt hs1, ne_of_lt (lt_trans hs1 hs12)]
  have hc_3R : ({s₁, s₂, s₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hs23)]
    simp [ne_of_lt hs12, ne_of_lt (lt_trans hs12 hs23)]
  have hc_4 : ({0, s₁, s₂, s₃} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, hc_3R]
    simp [ne_of_lt hs1, ne_of_lt (lt_trans hs1 hs12), ne_of_lt (lt_trans hs1 (lt_trans hs12 hs23))]
  have hc2 : crtOpenCount q h₁ h₂ ({s₁, s₂} : Finset ℕ) = q - 4 := by
    rw [hcnt _ (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> linarith), hc_pair]
  have hc3L : crtOpenCount q h₁ h₂ ({0, s₁, s₂} : Finset ℕ) = q - 6 := by
    rw [hcnt _ (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl <;> linarith), hc_3L]
  have hc3R : crtOpenCount q h₁ h₂ ({s₁, s₂, s₃} : Finset ℕ) = q - 6 := by
    rw [hcnt _ (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl <;> linarith), hc_3R]
  have hc4 : crtOpenCount q h₁ h₂ ({0, s₁, s₂, s₃} : Finset ℕ) = q - 8 := by
    rw [hcnt _ (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl | rfl <;> linarith), hc_4]
  have hq_q : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hq6_pos : (0 : ℚ) < (q : ℚ) - 6 := by linarith
  have hrat1 : (((q - 8 : ℕ) : ℚ) * ((q - 4 : ℕ) : ℚ)) / (((q - 6 : ℕ) : ℚ) * ((q - 6 : ℕ) : ℚ)) =
      (((q : ℚ) - 8) * ((q : ℚ) - 4)) / ((q : ℚ) - 6) ^ 2 := by
    rw [Nat.cast_sub (by linarith), Nat.cast_sub (by linarith), Nat.cast_sub (by linarith), sq]; norm_num
  have hrat2 : (((q : ℚ) - 8) * ((q : ℚ) - 4)) / ((q : ℚ) - 6) ^ 2 = 1 - 4 / ((q : ℚ) - 6) ^ 2 := by
    field_simp [ne_of_gt hq6_pos]; ring
  have hlt1 : 1 - 4 / ((q : ℚ) - 6) ^ 2 < 1 := by
    have := div_pos (by norm_num : (0 : ℚ) < 4) (sq_pos_of_pos hq6_pos); linarith
  refine ⟨⟨hc2, hc3L, hc3R, hc4⟩, by rw [hc2, hc3L, hc3R, hc4]; exact hrat1,
    by rw [hc2, hc3L, hc3R, hc4, hrat1]; exact hrat2,
    by rw [hc2, hc3L, hc3R, hc4, hrat1, hrat2]; exact hlt1⟩

-- SECTION 5: CAPSTONE SUMMARY BUNDLE (v3.29.0 TWIN PRIMES)

/-- **Capstone `v3.29.0` Twin-Primes BBGKY, Linear-Limit, Mod-35 & `w_orth` Repulsion Bundle:** -/
theorem twin_v329_bbgky_linear_mod35_and_worth_bundle :
    (∀ p M E2 E3 E4 rem1 rem2 rem3 : ℚ, p - 2 ≠ 0 →
      bbgkyN3 (bbgkyMainM p M E2 + rem1) (bbgkyMainE2 p E2 E3 + rem2)
          (bbgkyMainE3 p E3 E4 + rem3) - bbgkyN3 M E2 E3 =
        (2 * (2 * M - 3) / (p - 2)) * bbgkyN3 M E2 E3 + (6 / (p - 2)) * bbgkyN4 M E2 E3 E4 -
        (4 / (p - 2)) * (E2 - M ^ 2) ^ 2 -
        (4 / (p - 2) ^ 2) * (M * (E2 - M) ^ 2 +
          4 * (E2 - M) * ((M - 1) * (E2 - M ^ 2) + bbgkyN3 M E2 E3)) +
        (8 / (p - 2) ^ 3) * (E2 - M) ^ 3 +
        bbgkySpanRemN3 (bbgkyMainM p M E2) (bbgkyMainE2 p E2 E3 - bbgkyMainM p M E2 ^ 2)
          rem1 rem2 rem3) ∧
    (∀ (n : ℕ), 0 < n → ∀ (d : ℕ → ℚ) (p R_prev α : ℚ),
      let μ := (∑ i ∈ Finset.range n, d i) / (n : ℚ)
      let R := ((∑ i ∈ Finset.range n, d i ^ 2) / (n : ℚ)) / μ ^ 2
      let τ_lin := ((∑ i ∈ Finset.range n, (d i - μ) * (d ((i + 2) % n) - μ)) / (n : ℚ)) / μ ^ 2
      0 < μ → 5 ≤ p → α ≤ 1 → R_prev < 2 → R = deficitCascadeStepR p R_prev α →
      τ_lin ≤ R - 1 ∧ τ_lin < 1) ∧
    ((smallGapCube125.filter (fun t => !isMod35TripleAdmissible t.1 t.2.1 t.2.2)).length = 63 ∧
     (smallGapCube125.filter (fun t => isMod35TripleAdmissible t.1 t.2.1 t.2.2)).length = 62) ∧
    (∀ q : ℕ, Nat.Prime q → 5 ≤ q →
      let h₁ := twinShiftM q; let h₂ := q - twinShiftM q
      (1 / (q : ℚ)) * ∑ k ∈ Finset.range q,
        (openSlotInd q h₁ h₂ k - openSlotMean q) *
          (openSlotInd q h₁ h₂ (k + 1) - openSlotMean q) = -(4 : ℚ) / (q : ℚ) ^ 2 ∧
      (1 / (q : ℚ)) * ∑ k ∈ Finset.range q,
        (openSlotInd q h₁ h₂ k - openSlotMean q) *
          (openSlotInd q h₁ h₂ (k + 1) - openSlotMean q) < 0) ∧
    (∀ q s₁ s₂ s₃ : ℕ, Nat.Prime q → 11 ≤ q → 0 < s₁ → s₁ < s₂ → s₂ < s₃ → s₃ < twinArcA q →
      let h₁ := twinShiftM q; let h₂ := q - twinShiftM q
      let c2 := crtOpenCount q h₁ h₂ ({s₁, s₂} : Finset ℕ)
      let c3L := crtOpenCount q h₁ h₂ ({0, s₁, s₂} : Finset ℕ)
      let c3R := crtOpenCount q h₁ h₂ ({s₁, s₂, s₃} : Finset ℕ)
      let c4 := crtOpenCount q h₁ h₂ ({0, s₁, s₂, s₃} : Finset ℕ)
      ((c4 : ℚ) * (c2 : ℚ)) / ((c3L : ℚ) * (c3R : ℚ)) = 1 - 4 / ((q : ℚ) - 6) ^ 2 ∧
      ((c4 : ℚ) * (c2 : ℚ)) / ((c3L : ℚ) * (c3R : ℚ)) < 1) := by
  refine ⟨fun p M E2 E3 E4 r1 r2 r3 hpm2 =>
      (bbgky_N3_one_step_opens_N4_and_cancels_2Meps p M E2 E3 E4 r1 r2 r3).2.1 hpm2,
    fun n hn d p R_prev α hμ hp5 hα hRp hReq =>
      (linear_limit_tau_obs_le_R_sub_one_lt_one hn d).2.2 p R_prev α hμ hp5 hα hRp hReq,
    ⟨mod35_four_point_triple_extinction_63_of_125.2.2.2.2.1,
     mod35_four_point_triple_extinction_63_of_125.2.2.2.2.2.1⟩,
    fun q hq hq5 => ?_, fun q s₁ s₂ s₃ hq hq11 hs1 hs12 hs23 hs3 => ?_⟩
  · have ht := twin_strike_residues_distinct_and_nonadj hq hq5
    have hw := w_orth_lag1_covariance_eq_neg_four_div_q_sq hq5 ht.1 ht.2.1
      (ne_of_lt ht.2.2.1) ht.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2
    exact ⟨hw.2.2.1, hw.2.2.2⟩
  · have ht := twin_strike_residues_distinct_and_nonadj hq (by linarith)
    have hc := crt_four_point_conditional_negative_association hq11 ht.1 ht.2.1
      (ne_of_lt ht.2.2.1) ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1 hs1 hs12 hs23 hs3
    exact ⟨hc.2.2.1, hc.2.2.2⟩

end
end ExactFlickerTheorem.TwinPrimes.Research.TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge
